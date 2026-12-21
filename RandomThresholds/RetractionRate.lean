module

public import RandomThresholds.SymmetryRate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

def bandError (n : ℕ) := 6*(2^5*localCost n) + tinyRate n/(1-tinyRate n) +
  blockRate n/(1-blockRate n) + exp (-(n:ℝ)) + imageRate n/(1-imageRate n) + exp (-(n:ℝ))

lemma local_cost_scaled : Tendsto (fun n => L n*localCost n) atTop (𝓝 0) := by
  have e := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 25).comp
    (log_top.atTop_div_const (by norm_num : (0:ℝ)<5))).const_mul (2^10 * 5^25 * exp 200)
  rw [mul_zero] at e
  apply e.congr'
  apply Eventually.of_forall
  intro n
  simp only [localCost,Function.comp_apply,sub_eq_add_neg,exp_add]
  ring

lemma block_rate_scaled : Tendsto (fun n => L n*blockRate n) atTop (𝓝 0) := by
  have e := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 17).comp scaled_log_top).const_mul
    (exp 1 * 2 * 100^17)
  rw [mul_zero] at e
  apply e.congr'
  apply Eventually.of_forall
  intro n
  simp only [blockRate,Function.comp_apply]
  ring

lemma geometric_scaled {r : ℕ → ℝ} (h : Tendsto r atTop (𝓝 0))
    (a : Tendsto (fun n => L n*r n) atTop (𝓝 0)) :
    Tendsto (fun n => L n*(r n/(1-r n))) atTop (𝓝 0) := by
  have e := a.div ((tendsto_const_nhds (x := (1:ℝ))).sub h) (by simp)
  rw [zero_div] at e
  apply e.congr'
  exact Eventually.of_forall fun n => (mul_div_assoc (L n) (r n) (1-r n))

lemma log_scaled_inverse (a : ℝ) (m : ℕ) (hm : 2 ≤ m) :
    Tendsto (fun n => L n*(a/L n^m)) atTop (𝓝 0) := by
  have e := (log_top.inv_tendsto_atTop.pow (m-1)).const_mul a
  rw [zero_pow (by omega : m-1 ≠ 0),mul_zero] at e
  apply e.congr'
  filter_upwards [log_top.eventually (eventually_gt_atTop 0)] with n hn
  change 0 < L n at hn
  dsimp only [Pi.inv_apply]
  rw [inv_pow,← div_eq_mul_inv,← mul_div_assoc,
    show L n^m = L n^(m-1)*L n by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  field_simp

lemma exp_order_scaled : Tendsto (fun n : ℕ => L n*exp (-(n:ℝ))) atTop (𝓝 0) := by
  have e := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e ?_ ?_
  · filter_upwards [log_top.eventually (eventually_ge_atTop 0)] with n hn
    exact mul_nonneg hn (exp_pos _).le
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,pow_one]
  exact mul_le_mul_of_nonneg_right ((log_le_sub_one_of_pos (by positivity : (0:ℝ) < n)).trans
    (sub_le_self _ zero_le_one)) (exp_pos _).le

lemma band_error_scaled : Tendsto (fun n => L n * bandError n) atTop (𝓝 0) := by
  have a := geometric_scaled tinyRate_zero (log_scaled_inverse _ 8 (by decide))
  have b := geometric_scaled blockRate_zero block_rate_scaled
  have c := geometric_scaled imageRate_zero (log_scaled_inverse _ 6 (by decide))
  have g := ((((((local_cost_scaled.const_mul (2^5)).const_mul 6).add a).add b).add
    exp_order_scaled).add c).add exp_order_scaled
  simp only [add_zero,mul_zero] at g
  exact g.congr' (Eventually.of_forall fun n => by dsimp only [bandError]; ring)
end RT
