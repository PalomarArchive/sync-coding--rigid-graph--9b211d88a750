module

public import RandomThresholds.VarianceProfile

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {r : ℕ → ℝ}

theorem graph_distance_law (hp : Valid r) :
    Approx (fun n => orderDistance false n (r n))
      (fun n => completeCurve (fullScale n (r n))) := by
  have a : Tendsto (fun n => asymCoreCov false n (r n)) atTop (𝓝 0) :=
    asym_core_independence false hp
  have b := (powerCost_log 0).const_mul 507
  simp only [pow_zero,one_mul,mul_zero] at b
  have e : Tendsto (fun n => orderDistance false n (r n) -
      completeCurve (fullScale n (r n)) - asymCoreCov false n (r n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [power_order_eventual,b.eventually (gt_mem_nhds he)] with n o h
    rw [Real.dist_eq,sub_zero]
    exact (o.distance_separation (hp n)).trans_lt h
  have t := e.add a
  rw [add_zero] at t
  apply t.congr'
  exact Eventually.of_forall fun n => by dsimp;ring

lemma completeCurve_peak {f : ℕ → ℝ} :
    Tendsto (fun n => completeCurve (f n)) atTop (𝓝 (1/4)) ↔
      Tendsto f atTop (𝓝 (2*log 2)) := by
  constructor
  · intro h
    have a : Tendsto (fun n => exp (-(f n/2))) atTop (𝓝 (1/2)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε he
      filter_upwards [h.eventually (lt_mem_nhds (show (1:ℝ)/4-ε^2 < 1/4 by
        exact sub_lt_self _ (by positivity)))] with n e
      rw [Real.dist_eq,abs_lt]
      unfold completeCurve at e
      constructor <;> nlinarith
    have v := (a.log (by norm_num)).const_mul (-2)
    rw [one_div,log_inv,neg_mul_neg] at v
    apply v.congr'
    exact Eventually.of_forall fun n => by dsimp only;rw [log_exp];ring
  · intro h
    have v : Continuous completeCurve := by unfold completeCurve;fun_prop
    have w := (v.tendsto _).comp h
    have g : completeCurve (2*log 2) = 1/4 := by
      rw [completeCurve,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),exp_neg,
        exp_log (by norm_num : (0:ℝ) < 2)]
      norm_num
    rw [g] at w
    exact w

theorem graph_order_peak_iff (hp : Valid r) :
    Tendsto (fun n => orderDistance false n (r n)) atTop (𝓝 (1/4)) ↔
      Tendsto (fun n : ℕ => (n:ℝ)^2*(1-r n)) atTop (𝓝 (2*log 2)) :=
  (graph_distance_law hp).limit.trans completeCurve_peak

end RT
