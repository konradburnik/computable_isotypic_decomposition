import ComputableLinearAlgebra.Resolution
import ComputableLinearAlgebra.Minors
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! The character formula and the transport of the group-algebra identities
to the given representation, as in Section 5. -/

namespace ComputableLinearAlgebra

open Matrix Module

section CharacterFormula

variable {G : Type*} [Group G] [Fintype G]

/-- The coefficient of a group element in the real character idempotent.
Here `d` is the real degree and `κ` is the real Schur factor. -/
noncomputable def characterWeight (χ : G → ℝ) (d κ : ℕ) (g : G) : ℝ :=
  (d : ℝ) / ((κ : ℝ) * Fintype.card G) * χ g⁻¹

noncomputable def characterIdempotent (χ : G → ℝ) (d κ : ℕ) : MonoidAlgebra ℝ G :=
  ∑ g, MonoidAlgebra.single g (characterWeight χ d κ g)

variable {n : ℕ}

/-- The projector formula in the paper. -/
noncomputable def characterProjector (ρ : G →* Matrix (Fin n) (Fin n) ℝ)
    (χ : G → ℝ) (d κ : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ g, characterWeight χ d κ g • ρ g

theorem characterProjector_eq_lift (ρ : G →* Matrix (Fin n) (Fin n) ℝ)
    (χ : G → ℝ) (d κ : ℕ) :
    characterProjector ρ χ d κ =
      MonoidAlgebra.lift ℝ _ G ρ (characterIdempotent χ d κ) := by
  simp [characterProjector, characterIdempotent, MonoidAlgebra.lift_single]

/-- A member of the representation commutant commutes with the projector. -/
theorem commute_characterProjector {ρ : G →* Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ g, Commute A (ρ g))
    (χ : G → ℝ) (d κ : ℕ) : Commute A (characterProjector ρ χ d κ) := by
  change A * characterProjector ρ χ d κ = characterProjector ρ χ d κ * A
  simp only [characterProjector, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact Finset.sum_congr rfl fun g _ => congrArg (characterWeight χ d κ g • ·) (hA g).eq

/-- Transpose the character sum and reindex it by group inversion. -/
theorem characterProjector_transpose {ρ : G →* Matrix (Fin n) (Fin n) ℝ}
    (hρ : ∀ g, (ρ g)ᵀ = ρ g⁻¹) {χ : G → ℝ} (hχ : ∀ g, χ g⁻¹ = χ g)
    (d κ : ℕ) : (characterProjector ρ χ d κ)ᵀ = characterProjector ρ χ d κ := by
  simp only [characterProjector, Matrix.transpose_sum, Matrix.transpose_smul, hρ]
  rw [← Equiv.sum_comp (Equiv.inv G)
    (fun g => characterWeight χ d κ g • ρ g⁻¹)]
  simp [characterWeight, hχ]

/-- The trace of the projector is its degree times the character multiplicity expression. -/
theorem trace_characterProjector (ρ : G →* Matrix (Fin n) (Fin n) ℝ)
    (χ : G → ℝ) (d κ : ℕ) :
    (characterProjector ρ χ d κ).trace =
      (d : ℝ) * ((1 / ((κ : ℝ) * Fintype.card G)) *
        ∑ g, (ρ g).trace * χ g⁻¹) := by
  simp only [characterProjector, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    characterWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  ring

variable {I : Type*} [Fintype I]

/-- The character idempotents give a resolution in the representation by applying
the algebra homomorphism extending the group action. The group-algebra identities
are inputs to this transport lemma. -/
theorem characterProjector_resolution (ρ : G →* Matrix (Fin n) (Fin n) ℝ)
    (χ : I → G → ℝ) (d κ : I → ℕ)
    (hid : ∀ i, IsIdempotentElem (characterIdempotent (χ i) (d i) (κ i)))
    (hmul : ∀ i j, i ≠ j →
      characterIdempotent (χ i) (d i) (κ i) * characterIdempotent (χ j) (d j) (κ j) = 0)
    (hsum : ∑ i, characterIdempotent (χ i) (d i) (κ i) = 1) :
    IsResolution (fun i => (characterProjector ρ (χ i) (d i) (κ i)).toLin') := by
  let f := (Matrix.toLinAlgEquiv' (R := ℝ) (n := Fin n)).toAlgHom.comp
    (MonoidAlgebra.lift ℝ _ G ρ)
  have he (i : I) : (characterProjector ρ (χ i) (d i) (κ i)).toLin' =
      f (characterIdempotent (χ i) (d i) (κ i)) := by
    rw [characterProjector_eq_lift]
    rfl
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
  · rw [he]
    exact (hid i).map f
  · simp only [he, ← map_mul, hmul i j hij, map_zero]
  · simp only [he, ← map_sum, hsum, map_one]

end CharacterFormula

section OracleFormula

variable {g n : ℕ}

/-- A finite sum of weighted representing matrices, indexed by the exact group enumeration.
The coefficient streams can be obtained from the streams of the inverse character values. -/
def projectorName (weight : Fin g → ℕ → ℚ)
    (q : Fin g → ℕ → Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℚ :=
  fun i j => sumName g (fun a => mulName (weight a) (fun l => q a l i j)) k

theorem projectorName_correct {weight : Fin g → ℕ → ℚ} {w : Fin g → ℝ}
    {q : Fin g → ℕ → Matrix (Fin n) (Fin n) ℚ} {A : Fin g → Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ a, IsCauchyName (weight a) (w a)) (hq : ∀ a, IsMatrixName (q a) (A a)) :
    IsMatrixName (projectorName weight q) (∑ a, w a • A a) := by
  intro i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact sumName_correct fun a => mulName_correct (hw a) (hq a i j)

/-- The factor d/(κ|G|) uses exact rational arithmetic. The input coefficient
stream names the character evaluated at the inverse of the enumerated element. -/
def characterWeightName (g d κ : ℕ) (q : ℕ → ℚ) : ℕ → ℚ :=
  mulName (fun _ => (d : ℚ) / ((κ : ℚ) * g)) q

theorem characterWeightName_correct {G : Type*} [Group G] [Fintype G]
    {χ : G → ℝ} {a : G} {q : ℕ → ℚ} (hq : IsCauchyName q (χ a⁻¹)) (d κ : ℕ) :
    IsCauchyName (characterWeightName (Fintype.card G) d κ q) (characterWeight χ d κ a) := by
  have hc := constName_correct ((d : ℚ) / ((κ : ℚ) * Fintype.card G))
  simpa only [characterWeightName, characterWeight, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
    using mulName_correct hc hq

/-- Assemble the character projector using names of the character and group actions. -/
theorem characterProjectorName_correct {G : Type*} [Group G] [Fintype G]
    (e : Fin (Fintype.card G) ≃ G) (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (χ : G → ℝ)
    (d κ : ℕ) {c : G → ℕ → ℚ} {q : G → ℕ → Matrix (Fin n) (Fin n) ℚ}
    (hc : ∀ a, IsCauchyName (c a) (χ a⁻¹)) (hq : ∀ a, IsMatrixName (q a) (ρ a)) :
    IsMatrixName
      (projectorName (fun i => characterWeightName (Fintype.card G) d κ (c (e i))) (q ∘ e))
      (characterProjector ρ χ d κ) := by
  rw [characterProjector, ← Equiv.sum_comp e (fun a => characterWeight χ d κ a • ρ a)]
  exact projectorName_correct (fun i => characterWeightName_correct (hc (e i)) d κ)
    (fun i => hq (e i))

end OracleFormula

end ComputableLinearAlgebra
