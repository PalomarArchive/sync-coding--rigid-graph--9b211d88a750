module

public import RandomThresholds.OrderDistance

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

theorem PowerOrder.dense_order_distance (o : PowerOrder n)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : 1/2 ≤ p) :
    |orderDistance false n p - completeVariance n p| ≤ 273*powerCost n := by
  have c := Set.Ioo_subset_Icc_self hp
  rw [abs_le]
  constructor
  · have a := o.graph_full_exception hp h
    have b := abs_le.mp (o.dense_separation hp h (· = n.factorial))
    have g := neg_le_abs (orderDeficit false n p (· = n.factorial))
    have t := orderDistance_ge false n c (· = n.factorial)
    linarith only [a,b.2,g,t,power_sym n]
  · rw [sub_le_iff_le_add]
    apply orderDistance_le
    intro P
    have a := o.dense_separation hp h P
    have t := graph_exception_bound n c P
    have b := abs_sub_abs_le_abs_sub (orderDeficit false n p P) (graphException n p P)
    linarith only [a,b,t,power_pos n]

lemma RateOrder.cov_late (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : 1/2 ≤ p) (d : Bool) : |covApprox n (trialMean d n p) 1| ≤ symRate n := by
  have e := o.A_late ((o.half_order h).trans (trial_lower d n hp.1.le))
  have a := o.transition_unit (trialMean d n p) zero_le_one
  have v := sub_nonneg.mpr (A_unit (trialMean d n p-L n)).2
  rw [covApprox,abs_of_nonneg (mul_nonneg a.1 v)]
  exact (mul_le_of_le_one_left v a.2).trans e

theorem PowerOrder.graph_distance (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |orderDistance false n p - completeVariance n p - covApprox n (n*p) 1| ≤
      274*powerCost n := by
  rcases le_total p (1/2) with h|h
  · have a := abs_le.mp (o.sparse_order_distance false hp h)
    have g := o.cov_sparse hp false h
    rw [trial_G,abs_le] at g
    have b := completeVariance_small o.toRateOrder hp h
    have t := completeVariance_nonneg n (Set.Ioo_subset_Icc_self hp)
    rw [abs_le]
    constructor <;> linarith only [a.1,a.2,g.1,g.2,b,t,power_sym n,power_pos n]
  · have t := o.cov_late hp h false
    rw [trial_G] at t
    exact ((abs_sub _ _).trans (add_le_add (o.dense_order_distance hp h) t)).trans
      (by linarith only [power_sym n])

end RT
