import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Projection
import Mathlib.Computability.Partrec
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-! Cauchy names, integer recovery, and recovery of idempotent ranks (Section 3). -/

namespace ComputableLinearAlgebra

def dyadic (k : ℕ) : ℚ := (1 / 2) ^ k

@[simp, norm_cast] theorem cast_dyadic (k : ℕ) :
    (dyadic k : ℝ) = (1 / 2 : ℝ) ^ k := by
  simp [dyadic]

/-- A rational stream is a name when each answer has the prescribed dyadic error. -/
def IsCauchyName (q : ℕ → ℚ) (x : ℝ) : Prop :=
  ∀ k, |(q k : ℝ) - x| ≤ (dyadic k : ℝ)

/-- Only the answer at precision 2 is queried. -/
def recoverInteger (q : ℕ → ℚ) : ℤ := round (q 2)

theorem recoverInteger_eq {q : ℕ → ℚ} {z : ℤ}
    (hq : IsCauchyName q (z : ℝ)) : recoverInteger q = z := by
  have h := hq 2
  rw [cast_dyadic] at h
  norm_num at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  unfold recoverInteger
  rw [← Rat.round_cast (α := ℝ)]
  apply round_eq_iff.mpr
  constructor
  · change (z : ℝ) - 1 / 2 ≤ (q 2 : ℝ)
    linarith
  · change (q 2 : ℝ) < (z : ℝ) + 1 / 2
    linarith

/-- A positive answer certifies nonzero using rational arithmetic alone. -/
def detectsNonzero (q : ℕ → ℚ) (k : ℕ) : Bool := decide (dyadic k < |q k|)

theorem ne_zero_of_detectsNonzero {q : ℕ → ℚ} {x : ℝ} (hq : IsCauchyName q x)
    {k : ℕ} (h : detectsNonzero q k = true) : x ≠ 0 := by
  have hr : (dyadic k : ℝ) < |(q k : ℝ)| := by
    exact_mod_cast (of_decide_eq_true h : dyadic k < |q k|)
  rintro rfl
  exact (by simpa only [sub_zero] using hq k : |(q k : ℝ)| ≤ dyadic k).not_gt hr

theorem exists_detectsNonzero {q : ℕ → ℚ} {x : ℝ} (hq : IsCauchyName q x)
    (hx : x ≠ 0) : ∃ k, detectsNonzero q k = true := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (show 0 < |x| / 2 by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨k, decide_eq_true ?_⟩
  have he := hq k
  have ht := abs_add_le (x - (q k : ℝ)) (q k : ℝ)
  rw [sub_add_cancel, abs_sub_comm x] at ht
  have hh : (dyadic k : ℝ) < |(q k : ℝ)| := by
    rw [← cast_dyadic] at hk
    linarith
  exact_mod_cast hh

/-- Each matrix entry has its own rational stream. -/
def IsMatrixName {m n : ℕ} (q : ℕ → Matrix (Fin m) (Fin n) ℚ)
    (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, IsCauchyName (fun k => q k i j) (A i j)

/-- The extra precision accounts for the number of diagonal entries. -/
def traceName {n : ℕ} (q : ℕ → Matrix (Fin n) (Fin n) ℚ) (k : ℕ) : ℚ :=
  (q (k + n)).trace

theorem traceName_correct {n : ℕ} {q : ℕ → Matrix (Fin n) (Fin n) ℚ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hq : IsMatrixName q A) :
    IsCauchyName (traceName q) A.trace := by
  intro k
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self.le
  have hsize : (n : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1 := by
    calc
      _ ≤ (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hn (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  calc
    |(traceName q k : ℝ) - A.trace|
      = |∑ i : Fin n, ((q (k + n) i i : ℝ) - A i i)| := by
        simp [traceName, Matrix.trace, Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin n, |(q (k + n) i i : ℝ) - A i i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (dyadic (k + n) : ℝ) :=
      Finset.sum_le_sum fun i _ => hq i i (k + n)
    _ ≤ (dyadic k : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        cast_dyadic, pow_add]
      rw [mul_left_comm]
      exact mul_le_of_le_one_right (by positivity) hsize

/-- An idempotent acts as the identity on its range and as zero on its kernel. -/
theorem trace_eq_rank_of_idempotent {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsIdempotentElem P) : P.trace = (P.rank : ℝ) := by
  have hL : IsIdempotentElem P.toLin' := by
    change IsIdempotentElem (Matrix.toLinAlgEquiv' P)
    exact hP.map Matrix.toLinAlgEquiv'
  have hp := (LinearMap.isProj_range_iff_isIdempotentElem P.toLin').mpr hL
  have ht := hp.trace
  rw [Matrix.trace_toLin'_eq, Matrix.toLin'_apply'] at ht
  exact ht

/-- An oracle procedure for the rank of an idempotent matrix. -/
def recoverRank {n : ℕ} (q : ℕ → Matrix (Fin n) (Fin n) ℚ) : ℕ :=
  (recoverInteger (traceName q)).toNat

theorem recoverRank_correct {n : ℕ} {q : ℕ → Matrix (Fin n) (Fin n) ℚ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hq : IsMatrixName q P)
    (hP : IsIdempotentElem P) : recoverRank q = P.rank := by
  have ht := traceName_correct hq
  rw [trace_eq_rank_of_idempotent hP] at ht
  have hi : IsCauchyName (traceName q) ((P.rank : ℤ) : ℝ) := by simpa using ht
  simp [recoverRank, recoverInteger_eq hi]

end ComputableLinearAlgebra
