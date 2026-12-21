module

public import RandomThresholds.PowerScale

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

structure PowerOrder (n : ℕ) : Prop extends TableOrder n where
  sharpBand : ∀ p ∈ Set.Icc (0:ℝ) 1, Band n p →
    prob (edges false n) p (fun u => twoPlus false u ∧ ¬Core (net false u)) ≤ bandPower n ∧
    prob (edges false n) p (fun u => J false u = 0 ∧ ¬Core (Comp (net false u))) ≤ bandPower n

lemma power_order_eventual : ∀ᶠ n in atTop, PowerOrder n := by
  filter_upwards [table_order_eventual,band_retraction_power] with n a g using ⟨a,g⟩

lemma RateOrder.power_pair (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hd : 99/100*L n ≤ trialMean d n p) :
    |prob (edges d n) p (twoPlus d) - transition n (trialMean d n p) 1| ≤ symRate n ∧
    |prob (edges d n) p (fun u => J d u = 0) - transition n (trialMean d n p) 0| ≤ symRate n := by
  rcases le_total (n*p) (24*L n) with g|g
  · simp only [transition,ite_eq_right (not_lt.mpr hd)]
    have v := RateRange.power_pair ⟨o.size,o.large,hp,g⟩ o hd
    have t : 12*symRate n^2 ≤ symRate n := by nlinarith [symRate_small o.large,symRate_pos n]
    exact ⟨v.1.trans t,v.2.trans t⟩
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
    linarith only [b.1,b.2,z.1,z.2,e,v,f,w,o.inv]

end RT
