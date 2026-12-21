import ComputableLinearAlgebra.Projectors

/-! Block diagonalization from the named projectors, with the dimensions recovered
before the minor searches. -/

namespace ComputableLinearAlgebra

open Matrix Module

variable {n : ℕ}

noncomputable def rangeBasisOfMinor {P : Matrix (Fin n) (Fin n) ℝ}
    {r : ℕ} (hr : r = P.rank) {b : Minor n n r} (hb : (P.submatrix b.1 b.2).det ≠ 0) :
    Basis (Fin r) ℝ (LinearMap.range P.toLin') := by
  let v (i : Fin r) : LinearMap.range P.toLin' := ⟨P.col (b.2 i), by
    rw [Matrix.toLin'_apply', Matrix.range_mulVecLin]
    exact Submodule.subset_span (Set.mem_range_self (b.2 i))⟩
  have ⟨hind, hspan⟩ := columns_of_rank_minor hr hb
  have hv : LinearIndependent ℝ v :=
    LinearIndependent.of_comp (LinearMap.range P.toLin').subtype hind
  have hc : Fintype.card (Fin r) = finrank ℝ (LinearMap.range P.toLin') := by
    rw [Fintype.card_fin, Matrix.toLin'_apply']
    exact hr
  exact Basis.mk hv (hv.span_eq_top_of_card_eq_finrank' hc).ge

@[simp] theorem rangeBasisOfMinor_apply {P : Matrix (Fin n) (Fin n) ℝ}
    {r : ℕ} (hr : r = P.rank) {b : Minor n n r} (hb : (P.submatrix b.1 b.2).det ≠ 0)
    (j : Fin r) : (rangeBasisOfMinor hr hb j : Fin n → ℝ) = P.col (b.2 j) := by
  simp [rangeBasisOfMinor, Basis.mk_apply]

variable {I : Type*} [Fintype I]

/-- Selection of the indexed columns uses the same oracle program on every block. -/
def selectBlockColumns (q : I → ℕ → Matrix (Fin n) (Fin n) ℚ) (i : I) :
    Part (Minor n n (recoverRank (q i))) :=
  findMinor (q i) (recoverRank (q i))

/-- Once a minor has been selected, the column entries are copied from the original names. -/
def blockColumnName (q : I → ℕ → Matrix (Fin n) (Fin n) ℚ)
    (b : ∀ i, Minor n n (recoverRank (q i))) (k : ℕ) :
    Matrix (Fin n) (Σ i, Fin (recoverRank (q i))) ℚ :=
  fun i j => q j.1 k i ((b j.1).2 j.2)

private theorem projected_idempotent {P : I → Matrix (Fin n) (Fin n) ℝ}
    (hP : IsResolution (fun i => (P i).toLin')) (i : I) : IsIdempotentElem (P i) := by
  have h := hP.idempotent i
  apply (Matrix.toLinAlgEquiv' (R := ℝ) (n := Fin n)).injective
  rw [map_mul]
  exact h

theorem selectBlockColumns_terminates {P : I → Matrix (Fin n) (Fin n) ℝ}
    (hP : IsResolution (fun i => (P i).toLin')) {q : I → ℕ → Matrix (Fin n) (Fin n) ℚ}
    (hq : ∀ i, IsMatrixName (q i) (P i)) (i : I) :
    (selectBlockColumns q i).Dom :=
  findIdempotentMinor_terminates (hq i) (projected_idempotent hP i)

/-- Execute all minor searches on their proved domain. The termination proof is
erased, so this procedure runs on the input rational streams. -/
def selectedMinors {P : I → Matrix (Fin n) (Fin n) ℝ}
    (hP : IsResolution (fun i => (P i).toLin')) {q : I → ℕ → Matrix (Fin n) (Fin n) ℚ}
    (hq : ∀ i, IsMatrixName (q i) (P i)) (i : I) :
    Minor n n (recoverRank (q i)) :=
  (selectBlockColumns q i).get (selectBlockColumns_terminates hP hq i)

theorem selectedMinors_mem {P : I → Matrix (Fin n) (Fin n) ℝ}
    (hP : IsResolution (fun i => (P i).toLin')) {q : I → ℕ → Matrix (Fin n) (Fin n) ℚ}
    (hq : ∀ i, IsMatrixName (q i) (P i)) (i : I) :
    selectedMinors hP hq i ∈ selectBlockColumns q i :=
  ⟨_, rfl⟩

variable {P : I → Matrix (Fin n) (Fin n) ℝ}
variable (hP : IsResolution (fun i => (P i).toLin')) {q : I → ℕ → Matrix (Fin n) (Fin n) ℚ}
variable (hq : ∀ i, IsMatrixName (q i) (P i))
variable {b : ∀ i, Minor n n (recoverRank (q i))}
variable (hb : ∀ i, b i ∈ selectBlockColumns q i)

/-- Zero ranks contribute no columns, since their block index is `Fin 0`. -/
noncomputable def diagonalizingBasis : Basis (Σ i, Fin (recoverRank (q i))) ℝ (Fin n → ℝ) :=
  hP.concatBasis fun i => rangeBasisOfMinor (recoverRank_correct (hq i) (projected_idempotent hP i))
    (findMinor_det_ne_zero (hq i) (hb i))

theorem diagonalizingBasis_name (j : Σ i, Fin (recoverRank (q i))) (i : Fin n) :
    IsCauchyName (fun k => blockColumnName q b k i j) (diagonalizingBasis hP hq hb j i) := by
  simp only [diagonalizingBasis, IsResolution.concatBasis_apply, rangeBasisOfMinor_apply]
  exact hq j.1 i ((b j.1).2 j.2)

include hP hq hb in
theorem blockDimensions_sum : ∑ i, recoverRank (q i) = n := by
  classical
  simpa [Fintype.card_sigma, Module.finrank_pi] using
    (finrank_eq_card_basis (diagonalizingBasis hP hq hb)).symm

/-- The basis is universal for the commutant of the resolution. -/
theorem diagonalizingBasis_offBlock [DecidableEq I] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i, Commute A (P i)) (i j : Σ i, Fin (recoverRank (q i))) (hij : i.1 ≠ j.1) :
    LinearMap.toMatrix (diagonalizingBasis hP hq hb) (diagonalizingBasis hP hq hb)
      A.toLin' i j = 0 := by
  apply IsResolution.concatBasis_toMatrix_offBlock hP _ _ _ i j hij
  intro l
  exact (hA l).map (Matrix.toLinAlgEquiv' (R := ℝ) (n := Fin n))

/-- There is a common block basis for the specified class, and the basis and its
dimensions are obtained by the named-projector procedure. -/
def HasNamedBlockBasis [DecidableEq I] (q : I → ℕ → Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin n) (Fin n) ℝ → Prop) : Prop :=
  let d := fun i => recoverRank (q i)
  ∃ (blocks : ∀ i, Minor n n (d i)) (U : Basis (Σ i, Fin (d i)) ℝ (Fin n → ℝ)),
    (∀ i, blocks i ∈ selectBlockColumns q i) ∧
    (∀ i j, IsCauchyName (fun k => blockColumnName q blocks k i j) (U j i)) ∧
    (∑ i, d i) = n ∧
    ∀ A, C A → ∀ i j : Σ i, Fin (d i), i.1 ≠ j.1 → LinearMap.toMatrix U U A.toLin' i j = 0

include hP hq in
/-- The selected columns of the named resolution give an oracle block
diagonalizer for any class contained in the commutant of the projections. -/
theorem namedBlockBasis_of_resolution [DecidableEq I]
    (C : Matrix (Fin n) (Fin n) ℝ → Prop) (hC : ∀ A, C A → ∀ i, Commute A (P i)) :
    HasNamedBlockBasis q C := by
  let b := selectedMinors hP hq
  have hb : ∀ i, b i ∈ selectBlockColumns q i := selectedMinors_mem hP hq
  exact ⟨b, diagonalizingBasis hP hq hb, hb,
    fun i j => diagonalizingBasis_name hP hq hb j i, blockDimensions_sum hP hq hb,
    fun A hA i j hij => diagonalizingBasis_offBlock hP hq hb A (hC A hA) i j hij⟩

end ComputableLinearAlgebra
