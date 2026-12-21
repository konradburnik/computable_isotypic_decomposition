import ComputableLinearAlgebra.Normalization
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! A rational oracle implementation of the Gram–Schmidt recurrence used in
Sections 5 and 6. -/

namespace ComputableLinearAlgebra

open Matrix InnerProductSpace

/-- An executable rational stream equipped with its approximation proof. -/
abbrev RealName (x : ℝ) := {q : ℕ → ℚ // IsCauchyName q x}

/-- Coordinatewise names of a vector in Euclidean space. -/
abbrev EuclideanName {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :=
  ∀ i : Fin n, RealName (x i)

private def innerStream {n : ℕ} (a b : Fin n → ℕ → ℚ) : ℕ → ℚ :=
  sumName n (fun i => mulName (b i) (a i))

private theorem innerStream_correct {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    {a b : Fin n → ℕ → ℚ} (ha : ∀ i, IsCauchyName (a i) (x i))
    (hb : ∀ i, IsCauchyName (b i) (y i)) : IsCauchyName (innerStream a b) (inner ℝ x y) := by
  simpa [innerStream, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] using
    sumName_correct (fun i => mulName_correct (hb i) (ha i))

private theorem inner_self_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ inner ℝ x x := by rw [real_inner_self_eq_norm_sq]; positivity

private theorem inner_self_ne_zero {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    inner ℝ x x ≠ 0 := by
  rw [real_inner_self_eq_norm_sq]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr hx)

private theorem normStream_correct {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    {a : Fin n → ℕ → ℚ} (ha : ∀ i, IsCauchyName (a i) (x i))
    (h : ∀ k, ∃ l, SqrtAccepts (innerStream a a) k l) :
    IsCauchyName (sqrtSearch (innerStream a a) h) ‖x‖ := by
  have he : Real.sqrt (inner ℝ x x) = ‖x‖ := by
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [← he]
  exact sqrtName_correct (innerStream_correct ha ha) (inner_self_nonneg x)

private def projectionEntryStream {n : ℕ} (a b : Fin n → ℕ → ℚ)
    (h : ∀ k, ∃ m, InvAccepts (innerStream a a) k m) (l : Fin n) : ℕ → ℚ :=
  mulName (mulName (innerStream a b) (invSearch (innerStream a a) h)) (a l)

private theorem projectionEntryStream_correct {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    {a b : Fin n → ℕ → ℚ} (ha : ∀ i, IsCauchyName (a i) (x i))
    (hb : ∀ i, IsCauchyName (b i) (y i)) (hx : x ≠ 0)
    (h : ∀ k, ∃ m, InvAccepts (innerStream a a) k m) (l : Fin n) :
    IsCauchyName (projectionEntryStream a b h l) ((inner ℝ x y / ‖x‖ ^ 2) * x l) := by
  rw [← real_inner_self_eq_norm_sq, div_eq_mul_inv]
  exact mulName_correct (mulName_correct (innerStream_correct ha hb)
    (invName_correct (innerStream_correct ha ha) (inner_self_ne_zero hx))) (ha l)

variable {n r : ℕ} {f : Fin r → EuclideanSpace ℝ (Fin n)}

private theorem gramSchmidt_coordinate (j : Fin r) (l : Fin n) :
    gramSchmidt ℝ f j l = f j l - ∑ i : Fin r,
      if i < j then (inner ℝ (gramSchmidt ℝ f i) (f j) / ‖gramSchmidt ℝ f i‖ ^ 2) *
        gramSchmidt ℝ f i l else 0 := by
  let g (i : Fin r) :=
    (inner ℝ (gramSchmidt ℝ f i) (f j) / ‖gramSchmidt ℝ f i‖ ^ 2) • gramSchmidt ℝ f i
  have he : f j = gramSchmidt ℝ f j + ∑ i ∈ Finset.Iio j, g i := by
    simpa [g] using gramSchmidt_def'' ℝ f j
  have hh := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x l) he
  change f j l = (gramSchmidt ℝ f j + ∑ i ∈ Finset.Iio j, g i) l at hh
  simp only [PiLp.add_apply] at hh
  change f j l = gramSchmidt ℝ f j l + (WithLp.ofLp (∑ i ∈ Finset.Iio j, g i)) l at hh
  rw [WithLp.ofLp_sum, Finset.sum_apply] at hh
  rw [← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun i : Fin r => i < j) = Finset.Iio j := by ext; simp
  rw [hfilter]
  simp only [g, PiLp.smul_apply, smul_eq_mul] at hh
  linarith

/-- Evaluate the Gram–Schmidt residual using the earlier residual names, in
the order of the input basis. Independence certifies every denominator. -/
def gramSchmidtName (hf : LinearIndependent ℝ f) (p : ∀ i, EuclideanName (f i))
    (j : Fin r) : EuclideanName (gramSchmidt ℝ f j) := by
  intro l
  let term (i : Fin r) : RealName
      (if i < j then (inner ℝ (gramSchmidt ℝ f i) (f j) / ‖gramSchmidt ℝ f i‖ ^ 2) *
        gramSchmidt ℝ f i l else 0) :=
    if hij : i < j then
      let g := gramSchmidtName hf p i
      let a := fun k => (g k).val
      let b := fun k => (p j k).val
      have ha k := (g k).property
      have hb k := (p j k).property
      have hx := gramSchmidt_ne_zero i hf
      have h := exists_invAccepts (innerStream_correct ha ha) (inner_self_ne_zero hx)
      ⟨projectionEntryStream a b h l, by
        rw [ite_eq_left hij]
        exact projectionEntryStream_correct ha hb hx h l⟩
    else
      ⟨fun _ => 0, by simpa [hij] using constName_correct 0⟩
  refine ⟨addName (p j l).val (negName (sumName r fun i => (term i).val)), ?_⟩
  rw [gramSchmidt_coordinate, sub_eq_add_neg]
  exact addName_correct (p j l).property (negName_correct (sumName_correct fun i => (term i).property))
termination_by j.val
decreasing_by exact hij

/-- Once a residual is known, divide its coordinates by its nonzero norm. -/
def gramSchmidtNormedName (hf : LinearIndependent ℝ f) (p : ∀ i, EuclideanName (f i))
    (j : Fin r) : EuclideanName (gramSchmidtNormed ℝ f j) := by
  intro l
  let g := gramSchmidtName hf p j
  let a := fun k => (g k).val
  have ha k := (g k).property
  have hs := exists_sqrtAccepts (innerStream_correct ha ha) (inner_self_nonneg (gramSchmidt ℝ f j))
  let v := sqrtSearch (innerStream a a) hs
  have hv := normStream_correct ha hs
  have hn := norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j hf)
  refine ⟨mulName (invSearch v (exists_invAccepts hv hn)) (g l).val, ?_⟩
  simpa [gramSchmidtNormed, PiLp.smul_apply] using
    mulName_correct (invName_correct hv hn) (g l).property

end ComputableLinearAlgebra
