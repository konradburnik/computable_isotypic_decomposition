import ComputableLinearAlgebra.Minors

/-! The two projectors in the paper's order-four exchange-matrix example. -/

namespace ComputableLinearAlgebra

open Matrix

def exchange4 (K : Type*) [Zero K] [One K] : Matrix (Fin 4) (Fin 4) K :=
  fun i j => if i.val + j.val = 3 then 1 else 0

def exchangeProjector4 {K : Type*} [Field K] (s : K) : Matrix (Fin 4) (Fin 4) K :=
  (1 / 2 : K) • (1 + s • exchange4 K)

private theorem exchange4_sq : exchange4 ℝ * exchange4 ℝ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exchange4, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

theorem exchangeProjector4_idempotent {s : ℝ} (hs : s ^ 2 = 1) :
    IsIdempotentElem (exchangeProjector4 s) := by
  change exchangeProjector4 s * exchangeProjector4 s = exchangeProjector4 s
  simp only [exchangeProjector4, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, exchange4_sq]
  module_nf
  norm_num [hs]

theorem exchangeProjector4_rank {s : ℝ} (hs : s ^ 2 = 1) :
    (exchangeProjector4 s).rank = 2 := by
  have ht := trace_eq_rank_of_idempotent (exchangeProjector4_idempotent hs)
  have he : (exchangeProjector4 s).trace = 2 := by
    norm_num [exchangeProjector4, exchange4, Matrix.trace, Matrix.diag,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Fin.sum_univ_succ]
  rw [he] at ht
  exact_mod_cast ht.symm

end ComputableLinearAlgebra
