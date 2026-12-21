import ComputableLinearAlgebra.Arithmetic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Encodable

/-! The additional scalar oracle operations used in Gram–Schmidt. -/

namespace ComputableLinearAlgebra

def negName (q : ℕ → ℚ) (k : ℕ) : ℚ := -q k

theorem negName_correct {q : ℕ → ℚ} {x : ℝ} (hq : IsCauchyName q x) :
    IsCauchyName (negName q) (-x) := by
  intro k
  rw [negName, Rat.cast_neg, neg_sub_neg, abs_sub_comm]
  exact hq k

def InvAccepts (q : ℕ → ℚ) (k m : ℕ) : Prop :=
  dyadic m < |q m| ∧ dyadic m ≤ (|q m| - dyadic m) * |q m| * dyadic k

private instance (q : ℕ → ℚ) (k m : ℕ) : Decidable (InvAccepts q k m) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem exists_invAccepts {q : ℕ → ℚ} {x : ℝ} (hq : IsCauchyName q x)
    (hx : x ≠ 0) (k : ℕ) : ∃ m, InvAccepts q k m := by
  have hpos : 0 < |x| := abs_pos.mpr hx
  have hδ : 0 < (dyadic k : ℝ) := by rw [cast_dyadic]; positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
    (show 0 < min (|x| / 4) ((|x| / 2) * (|x| / 2) * (dyadic k : ℝ)) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  rw [← cast_dyadic] at hm
  obtain ⟨hm₁, hm₂⟩ := lt_min_iff.mp hm
  have he := hq m
  have htri := abs_add_le (x - (q m : ℝ)) (q m : ℝ)
  rw [sub_add_cancel, abs_sub_comm x] at htri
  have hlow : |x| / 2 ≤ |(q m : ℝ)| - (dyadic m : ℝ) := by linarith
  have hlow' : |x| / 2 ≤ |(q m : ℝ)| := by linarith
  refine ⟨m, ?_, ?_⟩
  · exact_mod_cast (show (dyadic m : ℝ) < |(q m : ℝ)| by linarith)
  · have hb : (|x| / 2) * (|x| / 2) * (dyadic k : ℝ) ≤
        (|(q m : ℝ)| - (dyadic m : ℝ)) * |(q m : ℝ)| * (dyadic k : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hlow hlow' (by positivity) (by linarith)) hδ.le
    exact_mod_cast hm₂.le.trans hb

/-- Search for a rational enclosure separated from zero and sufficiently narrow
to certify the precision of its reciprocal. -/
def invSearch (q : ℕ → ℚ) (h : ∀ k, ∃ m, InvAccepts q k m) (k : ℕ) : ℚ :=
  (q (Nat.find (h k)))⁻¹

abbrev invName {q : ℕ → ℚ} {x : ℝ} (hq : IsCauchyName q x) (hx : x ≠ 0) : ℕ → ℚ :=
  invSearch q (exists_invAccepts hq hx)

theorem invName_correct {q : ℕ → ℚ} {x : ℝ} (hq : IsCauchyName q x) (hx : x ≠ 0) :
    IsCauchyName (invName hq hx) x⁻¹ := by
  intro k
  let m := Nat.find (exists_invAccepts hq hx k)
  obtain ⟨hm₁, hm₂⟩ := Nat.find_spec (exists_invAccepts hq hx k)
  have hc : (dyadic m : ℝ) < |(q m : ℝ)| := by exact_mod_cast hm₁
  have hqpos : 0 < |(q m : ℝ)| := by
    have : 0 ≤ (dyadic m : ℝ) := by rw [cast_dyadic]; positivity
    linarith
  have hqn : (q m : ℝ) ≠ 0 := abs_pos.mp hqpos
  have htri := abs_add_le ((q m : ℝ) - x) x
  rw [sub_add_cancel] at htri
  have hlow : |(q m : ℝ)| - (dyadic m : ℝ) ≤ |x| := by linarith [hq m]
  have hb : (dyadic m : ℝ) ≤
      (|(q m : ℝ)| - (dyadic m : ℝ)) * |(q m : ℝ)| * (dyadic k : ℝ) := by
    exact_mod_cast hm₂
  have hδ : 0 ≤ (dyadic k : ℝ) := by rw [cast_dyadic]; positivity
  change |((q m)⁻¹ : ℚ) - x⁻¹| ≤ (dyadic k : ℝ)
  rw [Rat.cast_inv, inv_sub_inv hqn hx, abs_div, abs_mul, abs_sub_comm x]
  apply (div_le_iff₀ (mul_pos hqpos (abs_pos.mpr hx))).mpr
  rw [mul_comm (dyadic k : ℝ), mul_comm |(q m : ℝ)|]
  exact (hq m).trans (hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hlow hqpos.le) hδ))

private def sqrtCandidate (n : ℕ) : ℚ := (Encodable.decode (α := ℚ) n.unpair.2).getD 0

def SqrtAccepts (q : ℕ → ℚ) (k n : ℕ) : Prop :=
  0 ≤ sqrtCandidate n ∧
    |sqrtCandidate n ^ 2 - q n.unpair.1| + dyadic n.unpair.1 ≤ dyadic k ^ 2

private instance (q : ℕ → ℚ) (k n : ℕ) : Decidable (SqrtAccepts q k n) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem exists_sqrtAccepts {q : ℕ → ℚ} {x : ℝ} (hq : IsCauchyName q x)
    (hx : 0 ≤ x) (k : ℕ) : ∃ n, SqrtAccepts q k n := by
  let r := Real.sqrt x
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = x := Real.sq_sqrt hx
  let e := (dyadic k : ℝ) ^ 2 / 2
  have he : 0 < e := by dsimp [e]; rw [cast_dyadic]; positivity
  let t := min 1 (e / (2 * r + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (show r < r + t by linarith)
  have ha₀ : 0 ≤ (a : ℝ) := hr.trans ha₁.le
  have ht₁ : t ≤ 1 := min_le_left _ _
  have ht₂ : t ≤ e / (2 * r + 1) := min_le_right _ _
  have hd : (a : ℝ) ^ 2 - x < e := by
    have hden : 0 < 2 * r + 1 := by positivity
    calc
      (a : ℝ) ^ 2 - x = ((a : ℝ) - r) * ((a : ℝ) + r) := by rw [← hrsq]; ring
      _ < t * (2 * r + 1) := by
        exact mul_lt_mul (by linarith) (by linarith) (by linarith) ht.le
      _ ≤ e := (le_div_iff₀ hden).mp ht₂
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < e / 2 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  rw [← cast_dyadic] at hm
  let n := Nat.pair m (Encodable.encode a)
  have hn : n.unpair = (m, Encodable.encode a) := Nat.unpair_pair _ _
  have hcan : sqrtCandidate n = a := by simp [sqrtCandidate, hn, Encodable.encodek]
  refine ⟨n, ?_, ?_⟩
  · rw [hcan]
    exact_mod_cast ha₀
  · rw [hcan, hn]
    have htri := abs_add_le ((a : ℝ) ^ 2 - x) (x - (q m : ℝ))
    have hnonneg : 0 ≤ (a : ℝ) ^ 2 - x := by rw [← hrsq]; nlinarith
    rw [sub_add_sub_cancel, abs_sub_comm x, abs_of_nonneg hnonneg] at htri
    have hs : |(a : ℝ) ^ 2 - (q m : ℝ)| + (dyadic m : ℝ) ≤ (dyadic k : ℝ) ^ 2 := by
      have := hq m
      dsimp [e] at hm hd
      linarith
    exact_mod_cast hs

/-- Approximate a nonnegative square root by testing rational squares against
rational enclosures of the input. -/
def sqrtSearch (q : ℕ → ℚ) (h : ∀ k, ∃ n, SqrtAccepts q k n) (k : ℕ) : ℚ :=
  sqrtCandidate (Nat.find (h k))

abbrev sqrtName {q : ℕ → ℚ} {x : ℝ} (hq : IsCauchyName q x) (hx : 0 ≤ x) : ℕ → ℚ :=
  sqrtSearch q (exists_sqrtAccepts hq hx)

theorem sqrtName_correct {q : ℕ → ℚ} {x : ℝ} (hq : IsCauchyName q x) (hx : 0 ≤ x) :
    IsCauchyName (sqrtName hq hx) (Real.sqrt x) := by
  intro k
  let n := Nat.find (exists_sqrtAccepts hq hx k)
  obtain ⟨ha, he⟩ := Nat.find_spec (exists_sqrtAccepts hq hx k)
  let a := (sqrtCandidate n : ℝ)
  have ha' : 0 ≤ a := by
    change 0 ≤ (sqrtCandidate (Nat.find (exists_sqrtAccepts hq hx k)) : ℝ)
    exact_mod_cast ha
  have hδ : 0 ≤ (dyadic k : ℝ) := by rw [cast_dyadic]; positivity
  have he' : |a ^ 2 - (q n.unpair.1 : ℝ)| + (dyadic n.unpair.1 : ℝ) ≤ (dyadic k : ℝ) ^ 2 := by
    change |sqrtCandidate n ^ 2 - q n.unpair.1| + dyadic n.unpair.1 ≤ dyadic k ^ 2 at he
    have hc := (Rat.cast_mono (K := ℝ)) he
    push_cast at hc
    simpa only [a, cast_dyadic] using hc
  have ht := abs_add_le (a ^ 2 - (q n.unpair.1 : ℝ)) ((q n.unpair.1 : ℝ) - x)
  rw [sub_add_sub_cancel] at ht
  have hsq : |a ^ 2 - x| ≤ (dyadic k : ℝ) ^ 2 :=
    ht.trans ((add_le_add_right (hq n.unpair.1) _).trans he')
  have hre : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hsum : |a - Real.sqrt x| ≤ a + Real.sqrt x := by
    rw [abs_le]
    constructor <;> linarith
  have hdiff : |a - Real.sqrt x| ^ 2 ≤ |a ^ 2 - x| := by
    conv_rhs => rw [← Real.sq_sqrt hx, sq_sub_sq, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ a + Real.sqrt x)]
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  have h := hdiff.trans hsq
  change |a - Real.sqrt x| ≤ (dyadic k : ℝ)
  nlinarith [abs_nonneg (a - Real.sqrt x)]

end ComputableLinearAlgebra
