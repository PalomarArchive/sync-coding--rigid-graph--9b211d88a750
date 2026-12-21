module

public import RandomThresholds.CoreAutoTV

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {r : ℕ → ℝ} {a : ℝ}

lemma RateOrder.atom_rescale (o : RateOrder n) (h : 1/2 < p)
    (g : 99/100*L n ≤ n*(1-p)) {k : ℕ} (hk : k < n) :
    L n^k*coreIsoTarget n p (· = k) =
      proxy n (n*(1-p)) 1 * (exp (-(n*(1-p)-K n))^k/k.factorial) := by
  rw [coreIsoTarget,graphShift,ite_eq_right (not_le.mpr h),
    min_eq_right (by linarith : 1-p ≤ p),poissonEvent_single,transition,ite_eq_right (not_lt.mpr g),
    ind,ite_eq_right hk.ne',mul_zero,add_zero,poissonMass,isoTarget,trial_G,
    ← o.t_scale,proxy,proxy,add_zero,mul_pow]
  have e := exp_add (-(n*(1-p)*exp (-(n*(1-p)-L n)))) (-exp (-(n*(1-p)-L n)))
  rw [show -((n*(1-p)+1)*exp (-(n*(1-p)-L n))) =
    -(n*(1-p)*exp (-(n*(1-p)-L n))) + -exp (-(n*(1-p)-L n)) by ring,e]
  ring

lemma critical_proxy_one {D : ℕ → ℝ}
    (h : Tendsto (fun n => D n-K n) atTop (𝓝 a)) :
    Tendsto (fun n => proxy n (D n) 1) atTop (𝓝 (F a)) := by
  have y := ((h.add_const 1).div_atTop log_top).add K_ratio
  rw [zero_add] at y
  have g := (y.mul h.neg.rexp).neg.rexp
  rw [one_mul] at g
  apply g.congr'
  filter_upwards [rate_order_eventual] with n o
  dsimp only [proxy]
  rw [← o.t_scale,← add_div]
  have := o.pos
  congr 2
  field_simp
  ring

theorem core_atom_limit (k : ℕ) (h : Tendsto (fun n => t r n-K n) atTop (𝓝 a)) :
    Tendsto (fun n => L n^k * coreIsoTarget n (r n) (· = k)) atTop
      (𝓝 (poissonMass (exp (-a)) k)) := by
  have g := (critical_proxy_one (D:=t r) h).mul ((h.neg.rexp.pow k).div_const k.factorial)
  apply g.congr'
  filter_upwards [within_critical (D:=t r) h,rate_order_eventual,eventually_gt_atTop k]
    with n b o hn
  have e : 1/2 < r n := by
    apply lt_of_mul_lt_mul_left _ o.hn.le
    unfold t at b
    linarith only [b.2,o.pos,o.big,o.bulk]
  exact (o.atom_rescale e b.1 hn).symm

lemma scaled_approx {f g : ℕ → ℝ} {C : ℝ}
    (h : ∀ᶠ n in atTop, |f n-g n| ≤ C*powerCost n) (k : ℕ) :
    Approx (fun n => L n^k*f n) (fun n => L n^k*g n) := by
  have e := (powerCost_log k).const_mul C
  rw [mul_zero] at e
  rw [Approx,tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ e
  filter_upwards [h,rate_order_eventual] with n a o
  rw [← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg o.pos.le _)]
  exact (mul_le_mul_of_nonneg_left a (pow_nonneg o.pos.le _)).trans_eq (by ring)

end RT
