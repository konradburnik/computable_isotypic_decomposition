import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Block

/-! Classical blockwise QR and transport back to the original coordinates (Section 6). -/

namespace ComputableLinearAlgebra

open Matrix Module InnerProductSpace
open scoped Matrix

/-- The input columns of ordinary QR, viewed as Euclidean vectors. -/
def qrColumns {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A.col j)

theorem qrColumns_independent {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    LinearIndependent ℝ (qrColumns A) :=
  LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ ((Fin n) → ℝ)).toLinearMap
    (Matrix.linearIndependent_col_iff_isUnit.mpr hA)

/-- The columns of the Q factor are exactly the normalized Gram–Schmidt columns. -/
noncomputable def qrQMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => gramSchmidtNormed ℝ (qrColumns A) j i

/-- Write a square real matrix in ordinary QR form using Gram–Schmidt on its columns. -/
theorem exists_positive_qr_with_columns {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A) :
    ∃ Q R : Matrix (Fin n) (Fin n) ℝ, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      A = Q * R ∧ R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧ Q = qrQMatrix A := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let f := qrColumns A
  have hf : LinearIndependent ℝ f := qrColumns_independent hA
  have hc : finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
    finrank_eq_card_basis e.toBasis
  let u := gramSchmidtOrthonormalBasis hc f
  let Q := e.toBasis.toMatrix u
  let R := u.toBasis.toMatrix f
  have hne (j : Fin n) : gramSchmidtNormed ℝ f j ≠ 0 := by
    have hu := gramSchmidtNormed_unit_length j hf
    intro hz
    simp [hz] at hu
  refine ⟨Q, R, ?_, ?_, ?_, gramSchmidtOrthonormalBasis_inv_isUpperTriangular hc f, ?_, ?_⟩
  · simpa [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      e.toMatrix_orthonormalBasis_conjTranspose_mul_self u
  · simpa [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      e.toMatrix_orthonormalBasis_self_mul_conjTranspose u
  · change A = e.toBasis.toMatrix u.toBasis * u.toBasis.toMatrix f
    rw [Basis.toMatrix_mul_toMatrix]
    rfl
  · intro j
    rw [show R j j = inner ℝ (u j) (f j) from OrthonormalBasis.repr_apply_apply u _ _]
    have hn := gramSchmidt_ne_zero j hf
    change 0 < inner ℝ (gramSchmidtOrthonormalBasis hc f j) (f j)
    rw [gramSchmidtOrthonormalBasis_apply hc (hne j), gramSchmidtNormed, real_inner_smul_left]
    have hdiag : inner ℝ (gramSchmidt ℝ f j) (f j) = ‖gramSchmidt ℝ f j‖ ^ 2 := by
      conv_lhs => arg 3; rw [gramSchmidt_def'' ℝ f j]
      rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq]
      rw [add_eq_left]
      apply Finset.sum_eq_zero
      intro i hi
      rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ f (Finset.mem_Iio.mp hi).ne', mul_zero]
    rw [hdiag]
    have := norm_pos_iff.mpr hn
    positivity

  · ext i j
    change u j i = gramSchmidtNormed ℝ f j i
    rw [gramSchmidtOrthonormalBasis_apply hc (hne j)]

theorem exists_positive_qr {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A) :
    ∃ Q R : Matrix (Fin n) (Fin n) ℝ, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      A = Q * R ∧ R.IsUpperTriangular ∧ ∀ i, 0 < R i i := by
  obtain ⟨Q, R, hQ, hQ', hQR, htri, hdiag, _⟩ := exists_positive_qr_with_columns A hA
  exact ⟨Q, R, hQ, hQ', hQR, htri, hdiag⟩

/-- A canonical choice of the ordinary QR factors. -/
theorem positive_qr {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A) :
    let Q := qrQMatrix A
    let R := Qᵀ * A
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ A = Q * R ∧
      R.IsUpperTriangular ∧ ∀ i, 0 < R i i := by
  obtain ⟨Q, R, hQ, hQ', hQR, htri, hdiag, he⟩ := exists_positive_qr_with_columns A hA
  have hR : Qᵀ * A = R := by rw [hQR, ← Matrix.mul_assoc, hQ, one_mul]
  simpa only [← he, hR] using And.intro hQ (And.intro hQ'
    (And.intro hQR (And.intro htri hdiag)))

variable {I : Type*} [Fintype I] [DecidableEq I] {d : I → ℕ} {n : ℕ}

/-- The algebraic step of the QX construction, using a block-indexed orthogonal
change-of-basis matrix and a QR factorization for each block. -/
theorem blockQR_transform (U : Matrix (Fin n) (Σ i, Fin (d i)) ℝ)
    (hU₁ : Uᵀ * U = 1) (hU₂ : U * Uᵀ = 1) (A : Matrix (Fin n) (Fin n) ℝ)
    (B Qb Rb : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (hA : Uᵀ * A * U = Matrix.blockDiagonal' B)
    (hQ : ∀ i, (Qb i)ᵀ * Qb i = 1) (hQR : ∀ i, B i = Qb i * Rb i) :
    let Q := U * Matrix.blockDiagonal' Qb * Uᵀ
    let X := U * Matrix.blockDiagonal' Rb * Uᵀ
    A = Q * X ∧ Qᵀ * Q = 1 ∧ Uᵀ * X * U = Matrix.blockDiagonal' Rb := by
  dsimp only
  constructor
  · have hB : Matrix.blockDiagonal' B = Matrix.blockDiagonal' Qb * Matrix.blockDiagonal' Rb := by
      rw [← Matrix.blockDiagonal'_mul]
      exact congrArg Matrix.blockDiagonal' (funext hQR)
    calc
      A = U * (Uᵀ * A * U) * Uᵀ := by
        simp only [← Matrix.mul_assoc, hU₂, one_mul]
        rw [Matrix.mul_assoc, hU₂, mul_one]
      _ = (U * Matrix.blockDiagonal' Qb * Uᵀ) *
            (U * Matrix.blockDiagonal' Rb * Uᵀ) := by
        rw [hA, hB]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᵀ U, hU₁, Matrix.one_mul]
  · constructor
    · have hB : (Matrix.blockDiagonal' Qb)ᵀ * Matrix.blockDiagonal' Qb = 1 := by
        rw [Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul]
        rw [show (fun i => (Qb i)ᵀ * Qb i) = 1 from funext hQ]
        exact Matrix.blockDiagonal'_one
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, hU₁, Matrix.one_mul, ← Matrix.mul_assoc
        (Matrix.blockDiagonal' Qb)ᵀ (Matrix.blockDiagonal' Qb), hB, Matrix.one_mul, hU₂]
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, hU₁, Matrix.one_mul, Matrix.mul_one]

/-- The diagonal blocks of a block matrix with a left inverse have left inverses. -/
theorem block_isUnit_of_left_inverse
    {B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℝ}
    {N : Matrix (Σ i, Fin (d i)) (Σ i, Fin (d i)) ℝ}
    (hN : N * Matrix.blockDiagonal' B = 1) (i : I) : IsUnit (B i) := by
  let L := N.submatrix (Sigma.mk i) (Sigma.mk i)
  have hL : L * B i = 1 := by
    ext a b
    have h := congrArg (fun M : Matrix (Σ j, Fin (d j)) (Σ j, Fin (d j)) ℝ =>
      M ⟨i, a⟩ ⟨i, b⟩) hN
    change (N * Matrix.blockDiagonal' B) ⟨i, a⟩ ⟨i, b⟩ = _ at h
    rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma] at h
    rw [Finset.sum_eq_single i] at h
    · simpa [L, Matrix.mul_apply, Matrix.one_apply] using h
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro c _
      rw [Matrix.blockDiagonal'_apply_ne B c b hj, mul_zero]
    · simp
  rw [Matrix.isUnit_iff_isUnit_det]
  exact Matrix.isUnit_det_of_left_inverse hL

/-- Blockwise ordinary QR yields the QX-type factorization relative to the supplied
orthogonal isotypic coordinates. -/
theorem exists_block_qx (U : Matrix (Fin n) (Σ i, Fin (d i)) ℝ)
    (hU₁ : Uᵀ * U = 1) (hU₂ : U * Uᵀ = 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hunit : IsUnit A)
    (B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (hA : Uᵀ * A * U = Matrix.blockDiagonal' B) :
    ∃ (Q X : Matrix (Fin n) (Fin n) ℝ) (R : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℝ),
      A = Q * X ∧ Qᵀ * Q = 1 ∧ Uᵀ * X * U = Matrix.blockDiagonal' R ∧
        ∀ i, (R i).IsUpperTriangular ∧ ∀ j, 0 < R i j j := by
  classical
  have hn : (Uᵀ * A⁻¹ * U) * Matrix.blockDiagonal' B = 1 := by
    rw [← hA]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ, hU₂, Matrix.one_mul, ← Matrix.mul_assoc A⁻¹ A,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hunit), Matrix.one_mul, hU₁]
  choose Q R hQ _ hQR htri hdiag using (fun i =>
    exists_positive_qr (B i) (block_isUnit_of_left_inverse hn i))
  have h := blockQR_transform U hU₁ hU₂ A B Q R hA hQ hQR
  exact ⟨_, _, R, h.1, h.2.1, h.2.2, fun i => ⟨htri i, hdiag i⟩⟩

end ComputableLinearAlgebra
