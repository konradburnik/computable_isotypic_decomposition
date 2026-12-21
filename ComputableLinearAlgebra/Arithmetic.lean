import ComputableLinearAlgebra.Cauchy
import Mathlib.Algebra.BigOperators.Fin

/-! Rational oracle operations used to evaluate traces, projectors, and minors. -/

namespace ComputableLinearAlgebra

def addName (q p : ℕ → ℚ) (k : ℕ) : ℚ := q (k + 1) + p (k + 1)

theorem addName_correct {q p : ℕ → ℚ} {x y : ℝ}
    (hq : IsCauchyName q x) (hp : IsCauchyName p y) :
    IsCauchyName (addName q p) (x + y) := by
  intro k
  specialize hq (k + 1)
  specialize hp (k + 1)
  rw [cast_dyadic, pow_succ] at hq hp
  rw [cast_dyadic, addName, Rat.cast_add]
  rw [show (q (k + 1) : ℝ) + p (k + 1) - (x + y) =
    ((q (k + 1) : ℝ) - x) + ((p (k + 1) : ℝ) - y) by ring]
  exact (abs_add_le ..).trans (by linarith)

theorem constName_correct (a : ℚ) : IsCauchyName (fun _ => a) (a : ℝ) := by
  intro k
  rw [sub_self, abs_zero, cast_dyadic]
  positivity

private theorem dyadic_le_one (k : ℕ) : (dyadic k : ℝ) ≤ 1 := by
  rw [cast_dyadic]
  exact pow_le_one₀ (by norm_num) (by norm_num)

private theorem abs_real_le {q : ℕ → ℚ} {x : ℝ} (h : IsCauchyName q x) :
    |x| ≤ |(q 0 : ℝ)| + 1 := by
  have ht := abs_add_le (x - (q 0 : ℝ)) (q 0 : ℝ)
  rw [sub_add_cancel, abs_sub_comm x] at ht
  linarith [h 0, dyadic_le_one 0]

private theorem abs_approx_le {q : ℕ → ℚ} {x : ℝ} (h : IsCauchyName q x) (k : ℕ) :
    |(q k : ℝ)| ≤ |(q 0 : ℝ)| + 2 := by
  have ht := abs_add_le ((q k : ℝ) - x) x
  rw [sub_add_cancel] at ht
  linarith [h k, dyadic_le_one k, abs_real_le h]

private def mulShift (q p : ℕ → ℚ) : ℕ := ⌈|q 0| + |p 0| + 3⌉₊

def mulName (q p : ℕ → ℚ) (k : ℕ) : ℚ :=
  q (k + mulShift q p) * p (k + mulShift q p)

theorem mulName_correct {q p : ℕ → ℚ} {x y : ℝ}
    (hq : IsCauchyName q x) (hp : IsCauchyName p y) :
    IsCauchyName (mulName q p) (x * y) := by
  intro k
  let s := mulShift q p
  let l := k + s
  have hs : |(q 0 : ℝ)| + |(p 0 : ℝ)| + 3 ≤ (s : ℝ) := by
    exact_mod_cast Nat.le_ceil (|q 0| + |p 0| + 3)
  have hs' : (s : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast s.lt_two_pow_self.le
  have hbound : |(q l : ℝ)| + |y| ≤ (2 : ℝ) ^ s := by
    linarith [abs_approx_le hq l, abs_real_le hp]
  change |((q l * p l : ℚ) : ℝ) - x * y| ≤ (dyadic k : ℝ)
  rw [Rat.cast_mul, show (q l : ℝ) * p l - x * y =
    (q l : ℝ) * ((p l : ℝ) - y) + ((q l : ℝ) - x) * y by ring]
  calc
    _ ≤ |(q l : ℝ)| * (dyadic l : ℝ) + (dyadic l : ℝ) * |y| := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_mul]
      gcongr
      · exact hp l
      · exact hq l
    _ = (|(q l : ℝ)| + |y|) * (dyadic l : ℝ) := by ring
    _ ≤ (2 : ℝ) ^ s * (dyadic l : ℝ) :=
      mul_le_mul_of_nonneg_right hbound (by rw [cast_dyadic]; positivity)
    _ = (dyadic k : ℝ) := by
      simp only [cast_dyadic, l, pow_add]
      rw [mul_left_comm, ← mul_pow]
      norm_num

def sumName : (n : ℕ) → (Fin n → ℕ → ℚ) → ℕ → ℚ
  | 0, _ => fun _ => 0
  | n + 1, q => addName (q 0) (sumName n fun i => q i.succ)

theorem sumName_correct {n : ℕ} {q : Fin n → ℕ → ℚ} {x : Fin n → ℝ}
    (hq : ∀ i, IsCauchyName (q i) (x i)) :
    IsCauchyName (sumName n q) (∑ i, x i) := by
  induction n with
  | zero =>
    simpa [sumName] using constName_correct 0
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact addName_correct (hq 0) (ih fun i => hq i.succ)

/-- Laplace expansion computes names for determinants, including the empty determinant. -/
def detName : (n : ℕ) → (ℕ → Matrix (Fin n) (Fin n) ℚ) → ℕ → ℚ
  | 0, _ => fun _ => 1
  | n + 1, q => sumName (n + 1) fun j =>
      mulName (fun _ => (-1 : ℚ) ^ (j : ℕ))
        (mulName (fun k => q k 0 j)
          (detName n fun k => (q k).submatrix Fin.succ j.succAbove))

theorem detName_correct {n : ℕ} {q : ℕ → Matrix (Fin n) (Fin n) ℚ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hq : IsMatrixName q A) :
    IsCauchyName (detName n q) A.det := by
  induction n with
  | zero =>
    simpa [detName] using constName_correct 1
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    apply sumName_correct
    intro j
    have hc : IsCauchyName (fun _ => (-1 : ℚ) ^ (j : ℕ)) ((-1 : ℝ) ^ (j : ℕ)) := by
      simpa using constName_correct ((-1 : ℚ) ^ (j : ℕ))
    have hm : IsCauchyName (detName n fun k => (q k).submatrix Fin.succ j.succAbove)
        (A.submatrix Fin.succ j.succAbove).det :=
      ih (fun i l => hq i.succ (j.succAbove l))
    rw [mul_assoc]
    exact mulName_correct hc (mulName_correct (hq 0 j) hm)

end ComputableLinearAlgebra
