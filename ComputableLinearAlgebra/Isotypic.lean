import ComputableLinearAlgebra.Projectors
import Mathlib.RepresentationTheory.Character

/-! Identification of projector ranges with spans of intertwiner images (Sections 4–5). -/

namespace ComputableLinearAlgebra

open LinearMap Module Representation

section Isotypic

variable {G I V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℝ V]
variable {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]

/-- The subspace spanned by the images of intertwiners from a given model representation. -/
def isotypicComponent (σ : Representation ℝ G V) (τ : (i : I) → Representation ℝ G (W i))
    (i : I) : Submodule ℝ V :=
  ⨆ f : IntertwiningMap (τ i) σ, LinearMap.range f.toLinearMap

/-- The projector formula for arbitrary real representation spaces. -/
noncomputable def weightedAction {S : Type*} [AddCommGroup S] [Module ℝ S]
    (ρ : Representation ℝ G S) (w : G → ℝ) : End ℝ S :=
  ∑ g, w g • ρ g

theorem intertwines_weightedAction
    (σ : Representation ℝ G V) (τ : (i : I) → Representation ℝ G (W i))
    {i : I} (f : IntertwiningMap (τ i) σ) (w : G → ℝ) :
    (weightedAction σ w).comp f.toLinearMap = f.toLinearMap.comp (weightedAction (τ i) w) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, weightedAction, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, IntertwiningMap.toLinearMap_apply,
    f.isIntertwining]

/-- If the weights act as the appropriate identity or zero on the model irreducibles,
and the images from these models span the representation, the images of the weighted
actions are exactly the isotypic components. -/
theorem range_weightedAction_eq_isotypic
    (σ : Representation ℝ G V) (τ : (i : I) → Representation ℝ G (W i))
    (w : G → ℝ) (i : I)
    (hself : weightedAction (τ i) w = 1)
    (hother : ∀ j, j ≠ i → weightedAction (τ j) w = 0)
    (hspan : (⨆ j, isotypicComponent σ τ j) = ⊤) :
    LinearMap.range (weightedAction σ w) = isotypicComponent σ τ i := by
  let P := weightedAction σ w
  have he (j : I) (f : IntertwiningMap (τ j) σ) (x : W j) :
      P (f x) = f (weightedAction (τ j) w x) :=
    DFunLike.congr_fun (intertwines_weightedAction σ τ f w) x
  apply le_antisymm
  · rw [← Submodule.map_top, ← hspan]
    simp only [isotypicComponent, Submodule.map_iSup]
    apply iSup_le
    intro j
    apply iSup_le
    intro f
    rintro y ⟨_, ⟨x, rfl⟩, rfl⟩
    change P (f x) ∈ isotypicComponent σ τ i
    rw [he]
    by_cases h : j = i
    · subst j
      rw [hself, Module.End.one_apply]
      have hle : LinearMap.range f.toLinearMap ≤ isotypicComponent σ τ _ :=
        le_iSup (fun a : IntertwiningMap _ σ => LinearMap.range a.toLinearMap) f
      exact hle (LinearMap.mem_range_self f.toLinearMap x)
    · rw [hother j h, LinearMap.zero_apply, map_zero]
      exact Submodule.zero_mem _
  · apply iSup_le
    intro f
    rintro y ⟨x, rfl⟩
    exact ⟨f x, by rw [he, hself, Module.End.one_apply]; rfl⟩

end Isotypic

section CharacterPairing

variable {G V W : Type*} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- Over the reals the character pairing counts the real dimension of the space of
intertwiners, so the self-pairing need not be one. -/
theorem real_character_pairing (ρ : Representation ℝ G V) (τ : Representation ℝ G W) :
    (Fintype.card G : ℝ)⁻¹ * ∑ g, ρ.character g * τ.character g⁻¹ =
      (finrank ℝ (IntertwiningMap τ ρ) : ℝ) := by
  let : Invertible (Nat.card G : ℝ) := invertibleOfNonzero (by
    rw [← Fintype.card_eq_nat_card]
    exact_mod_cast Fintype.card_ne_zero)
  simpa only [Fintype.card_eq_nat_card] using
    Representation.card_inv_mul_sum_char_mul_char_eq_finrank τ ρ

/-- Computing the character inner product of a decomposed character with one
irreducible row yields its multiplicity times the real Schur factor. -/
theorem multiplicity_pairing {I : Type*} [Fintype I] [DecidableEq I]
    (χ : I → G → ℝ) (κ m : I → ℕ) (i : I)
    (horth : ∀ j, (Fintype.card G : ℝ)⁻¹ * ∑ g, χ j g * χ i g⁻¹ =
      if j = i then (κ i : ℝ) else 0) :
    (Fintype.card G : ℝ)⁻¹ * ∑ g, (∑ j, (m j : ℝ) * χ j g) * χ i g⁻¹ =
      (m i : ℝ) * κ i := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp only [← Finset.mul_sum, mul_left_comm ((Fintype.card G : ℝ)⁻¹), horth]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

end CharacterPairing

end ComputableLinearAlgebra
