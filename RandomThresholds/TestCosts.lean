module

public import RandomThresholds.SharpImproved

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma implication_disagreement {E : Type*} (s : Finset E) (r : ℝ) (P Q : Finset E → Prop)
    (h : ∀ u, P u → Q u) :
    prob s r (fun u => ¬(P u ↔ Q u)) = prob s r Q - prob s r P := by
  rw [probability_disagreement]
  have v (u : Finset E) : ¬(P u ∧ ¬Q u) := fun a => a.2 (h u a.1)
  simp [prob,avg,ind,v]

lemma RateOrder.noFold_low (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hd : trialMean d n p ≤ 99/100*L n) :
    law d n p NoFold ≤ 40*symRate n := by
  apply le_trans _ ((o.low_range hp hd).few_below_rate hd)
  exact prob_mono _ _ (Set.Ioo_subset_Icc_self hp)
    fun _ _ h i _ hi _ => (noFold_iso o.order2 h i hi).elim

lemma RateOrder.twoPlus_cost (o : RateOrder n) (d : Bool) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    prob (edges d n) p (twoPlus d) - transition n (trialMean d n p) 1 ≤ 40*symRate n := by
  rcases le_total (trialMean d n p) (99/100*L n) with h|h
  · have a : prob (edges d n) p (twoPlus d) ≤ law d n p FewIsolates := by
      apply prob_mono _ _ (Set.Ioo_subset_Icc_self hp)
      intro u _ h
      apply few_iff.mpr
      have e := (twoPlus_iff.mp h).2
      rw [iso_num_net] at e
      omega
    linarith only [a,(o.low_range hp h).few_below_rate h,(o.transition_unit
      (trialMean d n p) zero_le_one).1]
  · linarith only [(abs_le.mp (o.power_pair hp h).1).2,symRate_pos n]

lemma RateOrder.complement_test (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    prob (edges false n) p (fun u => J false u = 0) -
      (transition n (n*p) 0 + (1-p)^(n.choose 2)) ≤ 88*symRate n := by
  rcases le_total (trialMean false n p) (99/100*L n) with h|h
  · linarith only [o.sparse_leaves_rate hp h,(o.transition_unit (n*p) (δ:=0) le_rfl).1]
  · have a := (abs_le.mp (o.power_pair hp h).2).2
    rw [trial_G] at a
    linarith only [a,symRate_pos n,pow_nonneg (flip_open hp).1.le (n.choose 2)]

lemma RateOrder.test_asym (o : RateOrder n) (d : Bool) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    law d n p (fun R => ¬(Asym R ↔ LocalAsym R)) ≤ 40*powerCost n := by
  apply (asym_test_error d (Set.Ioo_subset_Icc_self hp)).trans
  have a : min p (1-p) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨lt_min hp.1 (flip_open hp).1,(min_le_left _ _).trans_lt hp.2⟩
  exact (o.residual_uniform d a (by
    rcases le_total p (1-p) with e|e
    · linarith only [e,min_le_left p (1-p)]
    · linarith only [e,min_le_right p (1-p)])).trans (by linarith only [power_sym n])

end RT
