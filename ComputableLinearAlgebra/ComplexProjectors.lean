import Mathlib.RepresentationTheory.Character
import Mathlib.Tactic

/-! The complex character projector acts on an irreducible by either identity or
zero, as used in the real, complex, and quaternionic cases of Section 5. -/

namespace ComputableLinearAlgebra

open Module Representation
open scoped Classical

variable {K G V W : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Group G] [Fintype G]
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [AddCommGroup W] [Module K W] [FiniteDimensional K W]

noncomputable def complexCharacterProjector (ψ : Representation K G W)
    (ρ : Representation K G V) : End K V :=
  ((finrank K W : K) * (Fintype.card G : K)⁻¹) • ∑ g, ψ.character g⁻¹ • ρ g

omit [CharZero K] [IsAlgClosed K] [FiniteDimensional K V] [FiniteDimensional K W] in
private theorem projector_isIntertwining (ψ : Representation K G W)
    (ρ : Representation K G V) (g : G) :
    complexCharacterProjector ψ ρ * ρ g = ρ g * complexCharacterProjector ψ ρ := by
  let S : End K V := ∑ h, ψ.character h⁻¹ • ρ h
  have hconj : ρ g * S * ρ g⁻¹ = S := by
    simp only [S, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← map_mul]
    rw [← Equiv.sum_comp (MulAut.conj g).toEquiv
      (fun h => ψ.character h⁻¹ • ρ h)]
    apply Finset.sum_congr rfl
    intro h _
    change ψ.character h⁻¹ • ρ (g * h * g⁻¹) =
      ψ.character ((g * h * g⁻¹)⁻¹) • ρ (g * h * g⁻¹)
    have hi : (g * h * g⁻¹)⁻¹ = g * h⁻¹ * g⁻¹ := by group
    rw [hi, ψ.char_conj]
  have hcomm : S * ρ g = ρ g * S := by
    calc
      S * ρ g = (ρ g * S * ρ g⁻¹) * ρ g := congrArg (· * ρ g) hconj.symm
      _ = ρ g * S := by rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  change ((finrank K W : K) * (Fintype.card G : K)⁻¹) • S * ρ g =
    ρ g * (((finrank K W : K) * (Fintype.card G : K)⁻¹) • S)
  rw [smul_mul_assoc, mul_smul_comm, hcomm]

/-- Schur's lemma and character orthogonality identify the scalar of the
complex character projector on each irreducible representation. -/
theorem complexCharacterProjector_irreducible (ψ : Representation K G W)
    (ρ : Representation K G V) [IsIrreducible ψ] [IsIrreducible ρ] :
    complexCharacterProjector ψ ρ = if Nonempty (ψ.Equiv ρ) then 1 else 0 := by
  let F : IntertwiningMap ρ ρ :=
    ⟨complexCharacterProjector ψ ρ, fun g => projector_isIntertwining ψ ρ g⟩
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 F
  have hF : complexCharacterProjector ψ ρ = c • (1 : End K V) := by
    have hh := congrArg IntertwiningMap.toLinearMap hc
    exact hh.symm
  let : Invertible (Nat.card G : K) := invertibleOfNonzero (by
    rw [← Fintype.card_eq_nat_card]
    exact_mod_cast Fintype.card_ne_zero)
  have ho : (Fintype.card G : K)⁻¹ * ∑ g, ρ.character g * ψ.character g⁻¹ =
      if Nonempty (ψ.Equiv ρ) then (1 : K) else 0 := by
    simpa only [Fintype.card_eq_nat_card] using Representation.char_orthonormal ρ ψ
  have ht : LinearMap.trace K V (complexCharacterProjector ψ ρ) =
      (finrank K W : K) * (if Nonempty (ψ.Equiv ρ) then (1 : K) else 0) := by
    simp only [complexCharacterProjector, map_smul, map_sum, smul_eq_mul]
    change ((finrank K W : K) * (Fintype.card G : K)⁻¹) *
      (∑ g, ψ.character g⁻¹ * ρ.character g) = _
    simp_rw [mul_comm (ψ.character _), mul_assoc, ho]
  rw [hF, map_smul, LinearMap.trace_one, smul_eq_mul] at ht
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra K G) ρ.asModule
  have : Nontrivial V := ‹Nontrivial ρ.asModule›
  have hn : (finrank K V : K) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := K) (M := V)).ne'
  split_ifs with he
  · simp only [ite_eq_left he, mul_one] at ht
    obtain ⟨e⟩ := he
    rw [e.toLinearEquiv.finrank_eq] at ht
    have hc' : c = 1 := mul_right_cancel₀ hn (by simpa using ht)
    simp [hc', hF]
  · rw [ite_eq_right he, mul_zero] at ht
    have hc' : c = 0 := (mul_eq_zero.mp ht).resolve_right hn
    simp [hc', hF]

end ComputableLinearAlgebra
