module

public import RandomThresholds.CovSupremum

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

/-- Error from omitting the complement-isolate test in the graph rigidity row. -/
def omittedBias (n : ℕ) (p : ℝ) :=
  transition n (n*min p (1-p)) (graphShift p) - law false n p Rigid

theorem PowerOrder.omitted_dist (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |omittedBias n p - covApprox n (n*(1-p)) 0| ≤ 101*powerCost n := by
  have a := abs_le.mp (o.graph_joint hp)
  rw [omittedBias,graphShift,covApprox,abs_le]
  rw [graphJoint] at a
  split
  · rename_i h
    rw [ite_eq_left h] at a
    rw [min_eq_left (by linarith : p ≤ 1-p)]
    have g := o.A_late (o.half_order (p:=1-p) (by linarith))
    have v := sub_nonneg.mpr (A_unit (n*(1-p)-L n)).2
    have w := o.transition_unit (n*(1-p)) (δ:=0) le_rfl
    constructor <;> linarith only [a.1,a.2,mul_nonneg w.1 v,mul_le_of_le_one_left v w.2,
      g,power_sym n,power_pos n]
  · rename_i h
    rw [ite_eq_right h] at a
    rw [min_eq_right (by linarith : 1-p ≤ p)]
    constructor <;> linarith only [a.1,a.2,power_pos n]

theorem PowerOrder.omitted_profile (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |L n^2 * omittedBias n p - covProfile (n*(1-p)-K n)| ≤ covCost n := by
  have a := mul_le_mul_of_nonneg_left (o.omitted_dist hp) (sq_nonneg (L n))
  rw [← abs_of_nonneg (sq_nonneg (L n)),← abs_mul,mul_sub,abs_of_nonneg (sq_nonneg (L n))] at a
  apply ((abs_sub_le _ _ _).trans (add_le_add a (o.cov_analytic (n*(1-p))
    (δ:=0) ⟨le_rfl,zero_le_one⟩))).trans
  unfold covCost
  linarith only [mul_nonneg (sq_nonneg (L n)) (power_pos n).le]

theorem uniform_omitted_profile {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1,
      |L n^2*omittedBias n p - covProfile (n*(1-p)-K n)| < ε := by
  filter_upwards [power_order_eventual,covCost_zero.eventually (gt_mem_nhds he)] with n o e
  exact fun _ hp => (o.omitted_profile hp).trans_lt e

theorem omitted_peak_iff {p : ℕ → ℝ} (hp : Valid p) :
    Tendsto (fun n => L n^2*omittedBias n (p n)) atTop (𝓝 (2*exp (-2))) ↔
      Tendsto (fun n => n*(1-p n)-K n) atTop (𝓝 (-log 2)) := by
  have h : Approx (fun n => L n^2*omittedBias n (p n))
      (fun n => covProfile (n*(1-p n)-K n)) := by
    rw [Approx,tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ covCost_zero
    exact power_order_eventual.mono fun n o => o.omitted_profile (hp n)
  exact h.limit.trans covProfile_limit_iff

end RT
