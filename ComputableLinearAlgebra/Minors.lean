import ComputableLinearAlgebra.Arithmetic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The known-rank image-basis procedure from Section 3. -/

namespace ComputableLinearAlgebra

open Function Matrix Module

private theorem select_independent {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℝ V]
    (v : ι → V) : ∃ f : Fin (finrank ℝ (Submodule.span ℝ (Set.range v))) → ι,
      LinearIndependent ℝ (v ∘ f) := by
  classical
  obtain ⟨κ, a, ha, hspan, hind⟩ := exists_linearIndependent' ℝ v
  let : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  have hc : finrank ℝ (Submodule.span ℝ (Set.range v)) = Fintype.card κ := by
    rw [← hspan, finrank_span_eq_card hind]
  let e := (finCongr hc).trans (Fintype.equivFin κ).symm
  exact ⟨a ∘ e, hind.comp e e.injective⟩

abbrev Minor (m n r : ℕ) := (Fin r → Fin m) × (Fin r → Fin n)

/-- Any matrix has a nonzero minor of order its rank, including rank zero. -/
theorem exists_rank_minor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ b : Minor m n A.rank, (A.submatrix b.1 b.2).det ≠ 0 := by
  classical
  have hex := select_independent A.col
  rw [← A.rank_eq_finrank_span_cols] at hex
  obtain ⟨cols, hcols⟩ := hex
  let B := A.submatrix id cols
  have hb : LinearIndependent ℝ B.col := hcols
  have hr : B.rank = A.rank := by
    simpa [rank_transpose] using hb.rank_matrix (M := Bᵀ)
  have hex' := select_independent B.row
  rw [← B.rank_eq_finrank_span_row, hr] at hex'
  obtain ⟨rows, hrows⟩ := hex'
  refine ⟨(rows, cols), ?_⟩
  have hi : LinearIndependent ℝ (A.submatrix rows cols).row := hrows
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact Matrix.linearIndependent_row_iff_isUnit.mp hi

/-- The selected columns are independent and span the entire image. -/
theorem columns_of_rank_minor {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hr : r = A.rank) {b : Minor m n r} (hb : (A.submatrix b.1 b.2).det ≠ 0) :
    LinearIndependent ℝ (A.col ∘ b.2) ∧
      Submodule.span ℝ (Set.range (A.col ∘ b.2)) = LinearMap.range A.mulVecLin := by
  let restrict : (Fin m → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    LinearMap.pi fun i => LinearMap.proj (b.1 i)
  have hi : LinearIndependent ℝ (A.col ∘ b.2) :=
    LinearIndependent.of_comp restrict (Matrix.linearIndependent_cols_of_det_ne_zero hb)
  refine ⟨hi, ?_⟩
  rw [Matrix.range_mulVecLin]
  apply Submodule.eq_of_le_of_finrank_le
  · exact Submodule.span_mono (Set.range_comp_subset_range _ _)
  · rw [finrank_span_eq_card hi, Fintype.card_fin, ← Matrix.rank_eq_finrank_span_cols, hr]

/-- Enumerate all ordered choices, allowing duplicates. Repeated rows or columns
cannot pass the nonzero determinant test. -/
private def indexTuples (m : ℕ) : (r : ℕ) → List (Fin r → Fin m)
  | 0 => [Fin.elim0]
  | r + 1 => (List.finRange m).flatMap fun i => (indexTuples m r).map (Fin.cons i)

private theorem mem_indexTuples {m r : ℕ} (f : Fin r → Fin m) :
    f ∈ indexTuples m r := by
  induction r with
  | zero =>
    simp only [indexTuples, List.mem_singleton]
    exact Subsingleton.elim _ _
  | succ r ih =>
    rw [indexTuples, List.mem_flatMap]
    exact ⟨f 0, List.mem_finRange _, List.mem_map.2
      ⟨Fin.tail f, ih _, Fin.cons_self_tail f⟩⟩

private def allMinors (m n r : ℕ) : List (Minor m n r) :=
  (indexTuples m r).flatMap fun rows => (indexTuples n r).map fun cols => (rows, cols)

private theorem mem_allMinors {m n r : ℕ} (b : Minor m n r) : b ∈ allMinors m n r :=
  List.mem_flatMap.2 ⟨b.1, mem_indexTuples _, List.mem_map.2 ⟨b.2, mem_indexTuples _, rfl⟩⟩

def minorName {m n r : ℕ} (q : ℕ → Matrix (Fin m) (Fin n) ℚ)
    (b : Minor m n r) : ℕ → ℚ :=
  detName r fun k => (q k).submatrix b.1 b.2

theorem minorName_correct {m n r : ℕ} {q : ℕ → Matrix (Fin m) (Fin n) ℚ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hq : IsMatrixName q A) (b : Minor m n r) :
    IsCauchyName (minorName q b) (A.submatrix b.1 b.2).det :=
  detName_correct fun i j => hq (b.1 i) (b.2 j)

/-- At each stage test every order-`r` minor to that precision. -/
def minorAtStage {m n : ℕ} (q : ℕ → Matrix (Fin m) (Fin n) ℚ) (r k : ℕ) :
    Option (Minor m n r) :=
  (allMinors m n r).find? fun b => detectsNonzero (minorName q b) k

/-- Dovetail the tests of all minors, increasing the precision at each stage. -/
def findMinor {m n : ℕ} (q : ℕ → Matrix (Fin m) (Fin n) ℚ) (r : ℕ) :
    Part (Minor m n r) :=
  Nat.rfindOpt (minorAtStage q r)

theorem findMinor_terminates {m n : ℕ} {q : ℕ → Matrix (Fin m) (Fin n) ℚ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hq : IsMatrixName q A) {r : ℕ} (hr : r = A.rank) :
    (findMinor q r).Dom := by
  subst r
  obtain ⟨b, hb⟩ := exists_rank_minor A
  obtain ⟨k, hk⟩ := exists_detectsNonzero (minorName_correct hq b) hb
  apply Nat.rfindOpt_dom.mpr
  cases h : minorAtStage q A.rank k with
  | some a => exact ⟨k, a, h⟩
  | none =>
    exact False.elim ((List.find?_eq_none.mp h b (mem_allMinors b)) hk)

theorem findMinor_det_ne_zero {m n : ℕ} {q : ℕ → Matrix (Fin m) (Fin n) ℚ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hq : IsMatrixName q A) {r : ℕ}
    {b : Minor m n r} (hb : b ∈ findMinor q r) : (A.submatrix b.1 b.2).det ≠ 0 := by
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hb
  have ht := List.find?_some
    (p := fun b => detectsNonzero (minorName q b) k)
    (l := allMinors m n r) (a := b) hk
  exact ne_zero_of_detectsNonzero (minorName_correct hq b) ht

theorem findMinor_correct {m n : ℕ} {q : ℕ → Matrix (Fin m) (Fin n) ℚ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hq : IsMatrixName q A) {r : ℕ}
    (hr : r = A.rank) {b : Minor m n r} (hb : b ∈ findMinor q r) :
    LinearIndependent ℝ (A.col ∘ b.2) ∧
      Submodule.span ℝ (Set.range (A.col ∘ b.2)) = LinearMap.range A.mulVecLin :=
  columns_of_rank_minor hr (findMinor_det_ne_zero hq hb)

/-- On an idempotent, the rank supplied to the minor search is recovered from the input. -/
theorem findIdempotentMinor_terminates {n : ℕ} {q : ℕ → Matrix (Fin n) (Fin n) ℚ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hq : IsMatrixName q P) (hP : IsIdempotentElem P) :
    (findMinor q (recoverRank q)).Dom :=
  findMinor_terminates hq (recoverRank_correct hq hP)

end ComputableLinearAlgebra
