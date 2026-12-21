module

public import RandomThresholds.ExplicitSize

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma LargeSize.pow_exp (h : LargeSize n) {k : ℕ} {v w : ℝ}
    (e : k*log (L n) + v ≤ w) : L n^k * exp v ≤ exp w := by
  apply le_trans _ (exp_le_exp.mpr e)
  rw [exp_add,exp_nat_mul,exp_log h.positive]

lemma LargeSize.growth (h : LargeSize n) : L n^33 ≤ n := by
  have hs := h.size
  have e := h.pow_exp (k := 33) (v := 0) (w := L n) (by
    norm_num
    linarith [h.ll,h.ratio])
  rwa [exp_zero,mul_one,exp_L (by omega)] at e

lemma LargeSize.secondary (h : LargeSize n) : 15*L n^32/n ≤ 1 := by
  have hs := h.size
  rw [div_le_iff₀ (by positivity),one_mul]
  apply le_trans _ h.growth
  rw [pow_succ _ 32,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [h.high]) (pow_nonneg h.positive.le _)

lemma LargeSize.rate (h : LargeSize n) : RateOrder n := by
  refine ⟨h.size,by linarith [h.high],by linarith [h.ll],?_,?_⟩
  · rw [← exp_zero]
    exact h.pow_exp (by norm_num; linarith [h.ratio,h.ll])
  · have a : 4*L n^4 ≤ L n^5 := by
      rw [pow_succ _ 4,mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [h.high]) (pow_nonneg h.positive.le _)
    have g := pow_le_pow_right₀ (by linarith [h.high] : 1 ≤ L n) (show 5 ≤ 33 by decide)
    linarith only [a,g,h.growth]

end RT
