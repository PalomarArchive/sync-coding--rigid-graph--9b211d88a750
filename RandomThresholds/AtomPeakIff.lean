module

public import RandomThresholds.AtomDeficit

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {k : ℕ} {r : ℕ → ℝ}

lemma atomProfile_limit_iff (hk : 0 < k) {f : ℕ → ℝ} :
    Tendsto (fun n => atomProfile k (f n)) atTop (𝓝 (poissonMass k k)) ↔
      Tendsto f atTop (𝓝 (-log k)) := by
  have a : (0:ℝ) < k := by exact_mod_cast hk
  constructor
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have g := lt_min (atomLoss_pos he.ne') (atomLoss_pos (neg_neg_of_pos he).ne)
    have b := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos a) g)
    have e := mul_lt_of_lt_one_right (show 0 < poissonMass k k by unfold poissonMass;positivity) b
    filter_upwards [h.eventually (lt_mem_nhds e)] with n v
    rw [Real.dist_eq,sub_neg_eq_add]
    exact lt_of_not_ge fun w => not_lt_of_ge (atomProfile_gap hk he w) v
  · intro h
    have g : Continuous (atomProfile k) := by unfold atomProfile poissonMass;fun_prop
    have e := (g.tendsto _).comp h
    rw [show atomProfile k (-log k) = poissonMass k k by
      rw [atomProfile,neg_neg,exp_log a]] at e
    exact e

theorem aut_core_peak_iff (hp : Valid r) (hk : 2 ≤ k) :
    Tendsto (fun n => L n^k * coreAutLaw false n (r n) (· = k.factorial)) atTop
      (𝓝 (poissonMass k k)) ↔ Tendsto (fun n => t r n-K n) atTop (𝓝 (-log k)) := by
  have g : Approx (fun n => L n^k * coreAutLaw false n (r n) (· = k.factorial))
      (fun n => atomProfile k (t r n-K n)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [uniform_aut_profile hk he] with n e
    rw [Real.dist_eq,sub_zero]
    exact e _ (hp n)
  exact g.limit.trans (atomProfile_limit_iff (by omega))

theorem universals_core_peak_iff (hp : Valid r) (hk : 0 < k) :
    Tendsto (fun n => L n^k * coreIsoLaw n (r n) (· = k)) atTop
      (𝓝 (poissonMass k k)) ↔ Tendsto (fun n => t r n-K n) atTop (𝓝 (-log k)) := by
  have g : Approx (fun n => L n^k * coreIsoLaw n (r n) (· = k))
      (fun n => atomProfile k (t r n-K n)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [uniform_universal_profile hk he] with n e
    rw [Real.dist_eq,sub_zero]
    exact e _ (hp n)
  exact g.limit.trans (atomProfile_limit_iff hk)

end RT
