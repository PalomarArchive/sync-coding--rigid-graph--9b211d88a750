module

public import RandomThresholds.CovDamping

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateOrder.cov_analytic (o : RateOrder n) (D : ℝ) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0:ℝ) 1) :
    |L n^2 * covApprox n D δ - covProfile (D-K n)| ≤ 524*slowRate n := by
  rw [covApprox,transition]
  split
  · rename_i h
    have e := o.early_intensity h.le
    have g : 1 ≤ exp (-(D-K n))*symRate n := by
      rw [← o.t_scale]
      linarith only [mul_le_mul_of_nonneg_left e o.pos.le,o.large]
    have a := covProfile_pos (D-K n)
    rw [zero_mul,mul_zero,zero_sub,abs_neg,abs_of_pos a]
    linarith only [mul_le_mul_of_nonneg_right g a.le,
      mul_le_mul_of_nonneg_right (covProfile_tail (D-K n)) (symRate_pos n).le,o.sym_le,o.slow_pos]
  · rename_i h
    let v := (D+δ)*exp (-(D-L n))
    let t := exp (-(D-K n))
    have hv : L n*exp (-(D-L n))/2 ≤ v := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (by linarith only [h,hδ.1,o.pos]) (exp_pos _).le
    have b := o.damped_quadratic hv
    rw [o.t_scale] at b hv
    have u := damping_profile (exp_pos _).le hv o.slow_pos.le (o.damping_gap hδ D)
    exact ((abs_sub_le _ _ _).trans (add_le_add b u)).trans (le_of_eq (by ring))

lemma powerCost_log (k : ℕ) :
    Tendsto (fun n => L n^k * powerCost n) atTop (𝓝 0) := by
  have h := (exp_log_power_limit (a:=1/200) (by norm_num) k).mul
    (powerCost_polynomial (c:=1/200) (by norm_num))
  rw [zero_mul] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [← mul_assoc,mul_assoc (L n ^ k),← exp_add,neg_add_cancel,exp_zero,mul_one]

def covCost (n : ℕ) := 232*(L n^2 * powerCost n) + 524*slowRate n

lemma covCost_zero : Tendsto covCost atTop (𝓝 0) := by
  have h := ((powerCost_log 2).const_mul 232).add (slowRate_zero.const_mul 524)
  rw [mul_zero,mul_zero,zero_add] at h
  exact h

theorem PowerOrder.cov_profile (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) (d : Bool) :
    |L n^2 * asymCoreCov d n p - covProfile (trialMean d n p-K n)| ≤ covCost n := by
  have a := mul_le_mul_of_nonneg_left (o.covariance hp d) (sq_nonneg (L n))
  rw [← abs_of_nonneg (sq_nonneg (L n))] at a
  rw [← abs_mul,mul_sub,abs_of_nonneg (sq_nonneg (L n))] at a
  apply ((abs_sub_le _ _ _).trans (add_le_add a (o.cov_analytic (trialMean d n p)
    (δ:=1) ⟨zero_le_one,le_rfl⟩))).trans
  unfold covCost
  exact le_of_eq (by ring)

theorem uniform_covariance_profile {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1, ∀ d : Bool,
      |L n^2 * asymCoreCov d n p - covProfile (trialMean d n p-K n)| < ε := by
  filter_upwards [power_order_eventual,covCost_zero.eventually (gt_mem_nhds he)] with n o e
  exact fun _ hp d => (o.cov_profile hp d).trans_lt e

lemma covariance_difference {p : ℕ → ℝ} (hp : Valid p) (d : Bool) :
    Tendsto (fun n => L n^2*asymCoreCov d n (p n) - covProfile (trialMean d n (p n)-K n))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ covCost_zero
  exact power_order_eventual.mono fun n o => o.cov_profile (hp n) d

theorem covariance_window {p : ℕ → ℝ} (hp : Valid p) {x : ℝ}
    (h : Tendsto (fun n => trialMean d n (p n)-K n) atTop (𝓝 x)) :
    Tendsto (fun n => L n^2*asymCoreCov d n (p n)) atTop (𝓝 (covProfile x)) := by
  have g := (covariance_difference hp d).add ((covProfile_cont.tendsto _).comp h)
  rw [zero_add] at g
  exact g.congr' (Eventually.of_forall fun n => sub_add_cancel _ _)

end RT
