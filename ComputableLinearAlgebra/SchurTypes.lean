import ComputableLinearAlgebra.Projectors
import Mathlib.Basic.Complex.Basic

/-! The coefficient calculations comparing real and complex character projectors
in the three Schur types. -/

namespace ComputableLinearAlgebra

variable {G : Type*} [Group G] [Fintype G]

/-- A real-type row contributes the single projector with the same degree. -/
theorem characterWeight_real_type {χ : G → ℝ} {ψ : G → ℂ}
    (hχ : ∀ g, (χ g : ℂ) = ψ g) (d : ℕ) (g : G) :
    (characterWeight χ d 1 g : ℂ) =
      (d : ℂ) / (Fintype.card G : ℂ) * ψ g⁻¹ := by
  simp [characterWeight, hχ]

/-- A complex-type row contributes both distinct constituent projectors,
each of half the real degree. -/
theorem characterWeight_complex_type {χ : G → ℝ} {ψ ψ' : G → ℂ}
    (hχ : ∀ g, (χ g : ℂ) = ψ g + ψ' g) (d : ℕ) (g : G) :
    (characterWeight χ (2 * d) 2 g : ℂ) =
      (d : ℂ) / (Fintype.card G : ℂ) * ψ g⁻¹ +
        (d : ℂ) / (Fintype.card G : ℂ) * ψ' g⁻¹ := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold characterWeight
  push_cast
  rw [hχ]
  field_simp

/-- A quaternionic-type row has a repeated complex constituent. Its single
distinct projector has half the real degree and accounts for both copies. -/
theorem characterWeight_quaternionic_type {χ : G → ℝ} {ψ : G → ℂ}
    (hχ : ∀ g, (χ g : ℂ) = 2 * ψ g) (d : ℕ) (g : G) :
    (characterWeight χ (2 * d) 4 g : ℂ) =
      (d : ℂ) / (Fintype.card G : ℂ) * ψ g⁻¹ := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold characterWeight
  push_cast
  rw [hχ]
  field_simp
  ring

end ComputableLinearAlgebra
