module

public import RandomThresholds.DenseDependence

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma graph_extreme_iff {u : Finset (Edge n)} (hu : u ⊆ edges false n) :
    autCount (net false u) = n.factorial ↔ u = edges false n ∨ u = ∅ := by
  refine ⟨graph_extreme_order hu,?_⟩
  rintro (rfl|rfl)
  · exact autCount_full (net_full _) net_loop
  · rw [← autCount_comp net_loop,← net_comp,sdiff_empty]
    exact autCount_full (net_full _) net_loop

lemma graph_exception_bound (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) (P : ℕ → Prop) :
    |graphException n p P| ≤ completeVariance n p := by
  rw [graphException,abs_mul,abs_of_nonneg (pow_nonneg hp.1 _)]
  exact mul_le_mul_of_nonneg_left (graph_order_event n hp P) (pow_nonneg hp.1 _)

lemma completeVariance_nonneg (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ completeVariance n p :=
  mul_nonneg (pow_nonneg hp.1 _) (sub_nonneg.mpr (pow_le_one₀ hp.1 hp.2))

lemma completeVariance_small (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : p ≤ 1/2) :
    completeVariance n p ≤ symRate n :=
  (mul_le_of_le_one_right (pow_nonneg hp.1.le _) (sub_le_self _ (pow_nonneg hp.1.le _))).trans
    (o.full_small hp h)

lemma completeVariance_peak (n : ℕ) (p : ℝ) :
    1/4-completeVariance n p = (p^(n.choose 2)-1/2)^2 := by
  unfold completeVariance
  ring

lemma RateOrder.graph_full_exception (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : 1/2 ≤ p) :
    graphException n p (· = n.factorial) + completeVariance n p ≤ symRate n := by
  have a := order_full_upper n (Set.Ioo_subset_Icc_self hp)
  have b := o.full_small (flip_open hp) (by linarith)
  have e := mul_le_of_le_one_left (symRate_pos n).le
    (pow_le_one₀ hp.1.le hp.2.le (n:=n.choose 2))
  rw [graphException,completeVariance,ind,ite_eq_left rfl]
  linarith only [e,mul_le_mul_of_nonneg_left (a.trans (add_le_add le_rfl b))
    (pow_nonneg hp.1.le (n.choose 2))]

end RT
