import ComputableLinearAlgebra.BlockQR
import ComputableLinearAlgebra.Generators
import ComputableLinearAlgebra.NamedGramSchmidt

/-! Ordinary positive-diagonal QR on Cauchy names. -/

namespace ComputableLinearAlgebra

open Matrix

def qrQName {n : ℕ} {q : ℕ → Matrix (Fin n) (Fin n) ℚ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hq : IsMatrixName q A) (hA : IsUnit A) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (gramSchmidtNormedName (qrColumns_independent hA)
    (fun j i => ⟨fun l => q l i j, hq i j⟩) j i).val k

theorem qrQName_correct {n : ℕ} {q : ℕ → Matrix (Fin n) (Fin n) ℚ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hq : IsMatrixName q A) (hA : IsUnit A) :
    IsMatrixName (qrQName hq hA) (qrQMatrix A) :=
  fun i j => (gramSchmidtNormedName (qrColumns_independent hA)
    (fun j i => ⟨fun l => q l i j, hq i j⟩) j i).property

def qrRName {n : ℕ} {q : ℕ → Matrix (Fin n) (Fin n) ℚ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hq : IsMatrixName q A) (hA : IsUnit A) :
    ℕ → Matrix (Fin n) (Fin n) ℚ :=
  mulMatrixName (fun k => (qrQName hq hA k)ᵀ) q

theorem qrRName_correct {n : ℕ} {q : ℕ → Matrix (Fin n) (Fin n) ℚ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hq : IsMatrixName q A) (hA : IsUnit A) :
    IsMatrixName (qrRName hq hA) ((qrQMatrix A)ᵀ * A) :=
  mulMatrixName_correct (fun i j => qrQName_correct hq hA j i) hq

end ComputableLinearAlgebra
