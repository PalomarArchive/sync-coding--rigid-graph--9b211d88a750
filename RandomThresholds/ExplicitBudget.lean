module

public import RandomThresholds.ExplicitCosts

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma LargeSize.budget (h : LargeSize n) : powerCost n ≤ 210*(L n^16*symRate n) := by
  have a : 0 ≤ blockRate n := by unfold blockRate; positivity
  have b : 0 ≤ 1-blockRate n := by linarith [h.half]
  have c := symRate_pos n
  have d : 0 ≤ localCost n := by unfold localCost; positivity
  have f : 0 ≤ bandPower n := by unfold bandPower; positivity
  have g : exp (-(n:ℝ)) ≤ symRate n := by
    unfold symRate
    rw [exp_le_exp]
    linarith only [h.rate.thousands,h.high]
  have j : 1 ≤ L n^16 := one_le_pow₀ (by linarith [h.high])
  rw [powerCost,abs_of_nonneg f,bandPower]
  linarith only [h.local,h.block_cost,g,c,mul_le_mul_of_nonneg_right j c.le]

lemma LargeSize.budget_scaled (h : LargeSize n) :
    1000000000*powerCost n ≤ L n^17*symRate n := by
  rw [pow_succ,mul_comm (L n^16),mul_assoc]
  linarith only [h.budget,mul_nonneg (pow_nonneg h.positive.le 16) (symRate_pos n).le,mul_le_mul_of_nonneg_right h.high
    (mul_nonneg (pow_nonneg h.positive.le 16) (symRate_pos n).le)]

lemma LargeSize.band_cost (h : LargeSize n) : bandPower n ≤ 1/L n := by
  apply (power_band n).trans
  rw [le_div_iff₀ h.positive,mul_comm]
  apply le_trans _ h.subunit
  rw [pow_succ,mul_comm (L n^17),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [h.budget_scaled,power_pos n]) h.positive.le

/-- Explicit absolute accuracy, equal to n raised to -0.009999. -/
def numericalRate (n : ℕ) := exp (-(9999/1000000)*L n)

lemma LargeSize.numerical (h : LargeSize n) : 1000000000*powerCost n ≤ numericalRate n := by
  apply h.budget_scaled.trans
  apply le_trans _ h.exp_budget
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [h.high])
    (by decide)) (symRate_pos n).le

end RT
