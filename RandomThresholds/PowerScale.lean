module

public import RandomThresholds.BandPower

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

def powerCost (n : ℕ) := |bandPower n| + symRate n

lemma power_band (n : ℕ) : bandPower n ≤ powerCost n :=
  (le_abs_self _).trans (le_add_of_nonneg_right (symRate_pos n).le)

lemma power_sym (n : ℕ) : symRate n ≤ powerCost n :=
  le_add_of_nonneg_left (abs_nonneg _)

lemma power_pos (n : ℕ) : 0 < powerCost n := (symRate_pos n).trans_le (power_sym n)

lemma RateOrder.power_inv (o : RateOrder n) : 1/(n:ℝ) ≤ powerCost n :=
  o.inv.trans (power_sym n)

lemma RateOrder.power_order (o : RateOrder n) : 27131/(n:ℝ) ≤ powerCost n := by
  have e := o.six
  have w := symRate_pos n
  have g := pow_le_pow_left₀ w.le (symRate_small o.large) 5
  apply le_trans _ (power_sym n)
  rw [show (27131:ℝ)/n=27131*(1/(n:ℝ)) by ring]
  linarith only [e,mul_le_mul_of_nonneg_right g w.le,w]

lemma exp_log_power_limit {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun n => L n^k * exp (-(a*L n))) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (log_top.const_mul_atTop ha)
  have g := h.const_mul (a^k)⁻¹
  rw [mul_zero] at g
  apply g.congr'
  apply Eventually.of_forall
  intro n
  simp only [Function.comp_apply,mul_pow]
  rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ha.ne'),one_mul]

lemma sym_polynomial {c : ℝ} (hc : c < 1/100) :
    Tendsto (fun n => exp (c*L n)*symRate n) atTop (𝓝 0) := by
  have h := exp_log_power_limit (sub_pos.mpr hc) 0
  apply h.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [pow_zero,one_mul,symRate,← exp_add]
  congr 1
  ring

lemma block_polynomial {c : ℝ} (hc : c < 1/100) :
    Tendsto (fun n => exp (c*L n)*blockRate n) atTop (𝓝 0) := by
  have h := (exp_log_power_limit (sub_pos.mpr hc) 16).const_mul (2*exp 1)
  rw [mul_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [show -((1/100-c)*L n) = c*L n+ -(L n/100) by ring,exp_add,blockRate]
  ring

lemma local_polynomial {c : ℝ} (hc : c < 1/100) :
    Tendsto (fun n => exp (c*L n)*localCost n) atTop (𝓝 0) := by
  have h := (exp_log_power_limit (a:=1/5-c) (by linarith) 24).const_mul (2^10*exp 200)
  rw [mul_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [show -((1/5-c)*L n) = c*L n+ -(L n/5) by ring,exp_add,localCost,sub_eq_add_neg,exp_add]
  ring

theorem powerCost_polynomial {c : ℝ} (hc : c < 1/100) :
    Tendsto (fun n => exp (c*L n)*powerCost n) atTop (𝓝 0) := by
  have s := sym_polynomial hc
  have g : Tendsto (fun n : ℕ => exp (c*L n)*exp (-(n:ℝ))) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ s
    filter_upwards [rate_order_eventual] with n o
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact exp_le_exp.mpr (by linarith only [o.big,o.bulk,o.pos])
  have b := (block_polynomial hc).div ((tendsto_const_nhds (x:=(1:ℝ))).sub blockRate_zero)
    (by simp)
  have z := ((((local_polynomial hc).const_mul (6*2^5)).add (s.const_mul 2)).add b).add
    (g.const_mul 2)
  simp only [zero_div,mul_zero,add_zero] at z
  have w : Tendsto (fun n => exp (c*L n)*bandPower n) atTop (𝓝 0) := by
    apply z.congr'
    exact Eventually.of_forall fun n => by dsimp only [bandPower,Pi.div_apply];ring
  have y := w.abs.add s
  rw [abs_zero,zero_add] at y
  apply y.congr'
  exact Eventually.of_forall fun n => by dsimp only; rw [abs_mul,abs_of_pos (exp_pos _),powerCost,mul_add]

end RT
