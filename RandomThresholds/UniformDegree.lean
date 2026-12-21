module

public import RandomThresholds.Transition

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

def secondCost (n : ℕ) := |bandError n| + 1/L n^2

theorem secondCost_scaled : Tendsto (fun n => L n * secondCost n) atTop (𝓝 0) := by
  have a := band_error_scaled.abs.add (second_residual 1)
  rw [abs_zero,zero_add] at a
  apply a.congr'
  filter_upwards [rate_order_eventual] with n o
  simp only [abs_mul,abs_of_pos o.pos,one_mul,secondCost,mul_add]

structure ProfileOrder (n : ℕ) : Prop extends TableOrder n where
  precise : ∀ p ∈ Set.Icc (0:ℝ) 1, Band n p →
    prob (edges false n) p (fun u => twoPlus false u ∧ ¬Core (net false u)) ≤ bandError n ∧
    prob (edges false n) p (fun u => J false u = 0 ∧ ¬Core (Comp (net false u))) ≤ bandError n

lemma profile_order_eventual : ∀ᶠ n in atTop, ProfileOrder n := by
  filter_upwards [table_order_eventual,band_retraction_precise] with n a g using ⟨a,g⟩

lemma cost_band (n : ℕ) : bandError n ≤ secondCost n :=
  (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))

lemma cost_sq (n : ℕ) : 1/L n^2 ≤ secondCost n :=
  le_add_of_nonneg_left (abs_nonneg _)

lemma RateOrder.cost_sym (o : RateOrder n) : symRate n ≤ secondCost n :=
  o.sym_sq_inv.trans (cost_sq n)

lemma RateOrder.cost_pos (o : RateOrder n) : 0 < secondCost n :=
  (symRate_pos n).trans_le o.cost_sym

lemma RateOrder.cost_inv (o : RateOrder n) : 1/(n:ℝ) ≤ secondCost n := o.inv.trans o.cost_sym

lemma RateOrder.pair_transition (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hd : 99/100*L n ≤ trialMean d n p) :
    |prob (edges d n) p (twoPlus d) - transition n (trialMean d n p) 1| ≤ 2*(1/L n^2) ∧
    |prob (edges d n) p (fun u => J d u = 0) - transition n (trialMean d n p) 0| ≤ 2*(1/L n^2) := by
  rcases le_total (n*p) (24*L n) with g|g
  · simp only [transition,ite_eq_right (not_lt.mpr hd)]
    exact RateRange.precise_pair ⟨o.size,o.large,hp,g⟩ o hd
  have c := Set.Ioo_subset_Icc_self hp
  have a : 6*L n ≤ trialMean d n p := by linarith only [g,trial_lower d n c.1,o.pos]
  have e := o.high_degree d c g
  have v := twoPlus_markov d n c
  have f : prob (edges d n) p (twoPlus d) ≤ prob (edges d n) p (fun u => J d u = 0) :=
    prob_mono _ _ c fun _ _ hu => (twoPlus_iff.mp hu).1
  have w := (prob_bounds (edges d n) _ c (fun u => J d u = 0)).2
  have r (δ : ℝ) (hδ : δ ∈ Set.Icc (0:ℝ) 1) :=
    And.intro (o.transition_unit (trialMean d n p) hδ.1).2 (o.late_transition a hδ.2)
  have b := r 0 (by norm_num)
  have z := r 1 (by norm_num)
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [b.1,b.2,z.1,z.2,e,v,f,w,o.inv,o.sym_sq_inv,symRate_pos n]

end RT
