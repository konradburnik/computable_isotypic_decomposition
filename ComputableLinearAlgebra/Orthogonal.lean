import ComputableLinearAlgebra.Resolution
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! The orthogonal version of the resolution argument in Section 5. -/

namespace ComputableLinearAlgebra

open Matrix Module InnerProductSpace

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

/-- Images of two different projections are orthogonal when the first is self-adjoint. -/
theorem IsResolution.inner_range_eq_zero {P : I → End ℝ E} (h : IsResolution P)
    {i j : I} (hij : i ≠ j)
    (hs : ∀ x y, inner ℝ (P i x) y = inner ℝ x (P i y))
    (x : LinearMap.range (P i)) (y : LinearMap.range (P j)) :
    inner ℝ (x : E) (y : E) = 0 := by
  obtain ⟨z, hz⟩ := x.property
  rw [← hz, hs, h.apply_range i j y hij, inner_zero_right]

/-- Apply Gram–Schmidt separately to the supplied bases of the projected ranges. -/
noncomputable def orthogonalBlockBasis {P : I → End ℝ E} {d : I → ℕ}
    (b : ∀ i, Basis (Fin (d i)) ℝ (LinearMap.range (P i))) (i : I) :
    OrthonormalBasis (Fin (d i)) ℝ (LinearMap.range (P i)) :=
  letI : FiniteDimensional ℝ (LinearMap.range (P i)) := (b i).finiteDimensional_of_finite
  gramSchmidtOrthonormalBasis (finrank_eq_card_basis (b i)) (b i)

/-- The concatenated basis is orthonormal, using the orthogonality of distinct
ranges and the Gram–Schmidt construction inside each range. -/
theorem IsResolution.orthonormal_concat {P : I → End ℝ E} (h : IsResolution P)
    {d : I → ℕ} (b : ∀ i, Basis (Fin (d i)) ℝ (LinearMap.range (P i)))
    (hs : ∀ i x y, inner ℝ (P i x) y = inner ℝ x (P i y)) :
    Orthonormal ℝ (h.concatBasis fun i => (orthogonalBlockBasis b i).toBasis) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i, a⟩ ⟨j, c⟩
  simp only [IsResolution.concatBasis_apply, OrthonormalBasis.coe_toBasis]
  by_cases hij : i = j
  · subst j
    simpa using (orthonormal_iff_ite.mp (orthogonalBlockBasis b i).orthonormal a c)
  · rw [ite_eq_right (fun e => hij (congrArg Sigma.fst e))]
    exact h.inner_range_eq_zero hij (hs i) _ _

/-- The basis obtained by blockwise Gram–Schmidt still block-diagonalizes the
whole commutant. -/
theorem IsResolution.orthogonal_offBlock {P : I → End ℝ E} (h : IsResolution P)
    {d : I → ℕ} [DecidableEq I] (b : ∀ i, Basis (Fin (d i)) ℝ (LinearMap.range (P i)))
    (A : End ℝ E) (hA : ∀ i, Commute A (P i))
    (i j : Σ i, Fin (d i)) (hij : i.1 ≠ j.1) :
    let U := h.concatBasis fun i => (orthogonalBlockBasis b i).toBasis
    LinearMap.toMatrix U U A i j = 0 :=
  h.concatBasis_toMatrix_offBlock _ _ hA i j hij

/-- The matrix identity used to recognize self-adjoint projections. -/
theorem inner_symmetric_mulVec {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Pᵀ = P) (x y : Fin n → ℝ) :
    inner ℝ (WithLp.toLp 2 (P *ᵥ x) : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 y) =
      inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 (P *ᵥ y)) := by
  simp only [EuclideanSpace.inner_toLp_toLp, star_trivial]
  rw [dotProduct_comm (P *ᵥ y), ← Matrix.dotProduct_transpose_mulVec, hP]

end ComputableLinearAlgebra
