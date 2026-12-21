module

public import RandomThresholds.ExplicitDense

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma LargeSize.exp_budget (h : LargeSize n) :
    L n^18 * symRate n ≤ exp (-(9999/1000000)*L n) := by
  exact h.pow_exp (by norm_num; linarith only [h.ratio,h.ll])

lemma LargeSize.subunit (h : LargeSize n) : L n^18 * symRate n ≤ 1 := by
  apply h.exp_budget.trans
  rw [exp_le_one_iff]
  linarith only [h.high]

lemma LargeSize.local (h : LargeSize n) : localCost n ≤ symRate n := by
  apply le_trans _ (h.pow_exp (k := 25) (v := 200-L n/5) (w := -(L n/100))
    (by norm_num; linarith only [h.ratio,h.high]))
  unfold localCost
  rw [pow_succ _ 24,mul_comm (L n^24)]
  have a := h.positive
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num; linarith [h.high]) (by positivity)) (exp_pos _).le

lemma LargeSize.block_num (h : LargeSize n) : blockRate n ≤ 6*(L n^16*symRate n) := by
  have g := mul_le_mul_of_nonneg_right (show exp 1 ≤ 3 by linarith [exp_one_lt_d9])
    (mul_nonneg (pow_nonneg h.positive.le 16) (symRate_pos n).le)
  unfold blockRate
  unfold symRate at *
  linarith only [g]

lemma LargeSize.half (h : LargeSize n) : blockRate n ≤ 1/2 := by
  have a := h.subunit
  rw [show (18:ℕ) = 2 + 16 by decide,pow_add,mul_assoc] at a
  have z : 12 ≤ L n^2 := by nlinarith [h.high]
  linarith only [h.block_num,a,mul_le_mul_of_nonneg_right z
    (mul_nonneg (pow_nonneg h.positive.le 16) (symRate_pos n).le)]

lemma LargeSize.block_cost (h : LargeSize n) :
    blockRate n/(1-blockRate n) ≤ 12*(L n^16*symRate n) := by
  have v : 0 ≤ blockRate n := by unfold blockRate; positivity
  apply le_trans _ (show 2*blockRate n ≤ _ by linarith only [h.block_num])
  rw [div_le_iff₀ (by linarith [h.half] : 0 < 1-blockRate n)]
  nlinarith [h.half]

end RT
