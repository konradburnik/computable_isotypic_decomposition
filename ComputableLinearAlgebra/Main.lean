import ComputableLinearAlgebra.Diagonalization
import ComputableLinearAlgebra.Generators

/-! Composition of the nonorthogonal algorithm from Section 5, conditional on
certified real character data. -/

namespace ComputableLinearAlgebra

open Matrix Module

variable {G I : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
variable {n : ℕ}

/-- The exact finite group enumeration and generator words supply the inputs to
the character projector formula. -/
def projectorsFromGenerators (enum : Fin (Fintype.card G) ≃ G) (S : List G)
    (hS : Subgroup.closure {s | s ∈ S} = ⊤)
    (degrees schurFactors : I → ℕ) (chars : I → G → ℕ → ℚ)
    (q : G → ℕ → Matrix (Fin n) (Fin n) ℚ) (i : I) :
    ℕ → Matrix (Fin n) (Fin n) ℚ :=
  projectorName
    (fun j => characterWeightName (Fintype.card G) (degrees i) (schurFactors i) (chars i (enum j)))
    (fun j => wordMatrixName q (generatorWord S hS (enum j)))

/-- The nonorthogonal construction from the paper, starting with certified real
character rows. The supplied group-algebra identities are exactly the ones used
in the proof of the paper's projector proposition. -/
theorem universalBlockBasis_from_character_data
    (enum : Fin (Fintype.card G) ≃ G) (S : List G) (hS : Subgroup.closure {s | s ∈ S} = ⊤)
    (ρ : G →* Matrix (Fin n) (Fin n) ℝ)
    (χ : I → G → ℝ) (degrees schurFactors : I → ℕ)
    (chars : I → G → ℕ → ℚ) (q : G → ℕ → Matrix (Fin n) (Fin n) ℚ)
    (hchars : ∀ i g, IsCauchyName (chars i g) (χ i g⁻¹))
    (hq : ∀ g ∈ S, IsMatrixName (q g) (ρ g))
    (hid : ∀ i, IsIdempotentElem (characterIdempotent (χ i) (degrees i) (schurFactors i)))
    (hmul : ∀ i j, i ≠ j →
      characterIdempotent (χ i) (degrees i) (schurFactors i) *
        characterIdempotent (χ j) (degrees j) (schurFactors j) = 0)
    (hsum : ∑ i, characterIdempotent (χ i) (degrees i) (schurFactors i) = 1) :
    HasNamedBlockBasis (projectorsFromGenerators enum S hS degrees schurFactors chars q)
      (fun A => ∀ g, Commute A (ρ g)) := by
  let P : I → Matrix (Fin n) (Fin n) ℝ :=
    fun i => characterProjector ρ (χ i) (degrees i) (schurFactors i)
  have hp : IsResolution (fun i => (P i).toLin') :=
    characterProjector_resolution ρ χ degrees schurFactors hid hmul hsum
  have hrep (g : G) : IsMatrixName
      (wordMatrixName q (generatorWord S hS g)) (ρ g) :=
    generatorMatrixName_correct (q := q) ρ S hS hq g
  let qp := projectorsFromGenerators enum S hS degrees schurFactors chars q
  have hqp (i : I) : IsMatrixName (qp i) (P i) :=
    characterProjectorName_correct enum ρ (χ i) (degrees i) (schurFactors i)
      (c := chars i) (q := fun g => wordMatrixName q (generatorWord S hS g)) (hchars i) hrep
  exact namedBlockBasis_of_resolution (P := P) (q := qp) hp hqp
    (fun A => ∀ g, Commute A (ρ g)) (fun A hA i =>
      commute_characterProjector (ρ := ρ) (A := A) hA (χ i) (degrees i) (schurFactors i))

end ComputableLinearAlgebra
