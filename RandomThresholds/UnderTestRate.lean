module

public import RandomThresholds.GraphTestRate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma under_sparse_max (h : p ≤ 1/2) :
    2*p-p^2 ≤ 3/4 := by
  nlinarith [mul_nonneg (show 0 ≤ 1/2-p by linarith) (show 0 ≤ 3/2-p by linarith)]

theorem PowerOrder.underlying_gap (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) :
    law true n p (fun R => ¬(Core (Under R) ↔ Core R)) ≤ 84*powerCost n := by
  have g := o.direct_core (under_open hp) (under_sparse_max h)
  unfold law
  rw [implication_disagreement _ _ (fun u => Core (Under (net true u))) _
    (fun _ => core_of_under)]
  change law true n p Core - law true n p (fun R => Core (Under R)) ≤ _
  rw [law_under]
  linarith only [(abs_le.mp g).1,(abs_le.mp (o.sparse_transfer hp h)).2,
    o.under_transition hp,power_sym n]

lemma PowerOrder.graph_degree_gap (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 3/4) :
    law false n p (fun R => ¬(Core R ↔ TwoNeighbors R)) ≤ 80*powerCost n := by
  unfold law
  simp only [two_neighbors_net]
  rw [implication_disagreement _ _ _ _ (fun _ => graph_core_twoPlus o.order3)]
  change prob (edges false n) p (twoPlus false) - law false n p Core ≤ _
  have e := o.twoPlus_cost false hp
  rw [trial_G] at e
  linarith only [e,(abs_le.mp (o.direct_core hp h)).1,power_sym n]

theorem PowerOrder.underlying_degree_gap (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) :
    law true n p (fun R => ¬(Core R ↔ TwoNeighbors (Under R))) ≤ 164*powerCost n := by
  have g := o.graph_degree_gap (under_open hp) (under_sparse_max h)
  rw [← law_under] at g
  have c := Set.Ioo_subset_Icc_self hp
  apply le_trans _ (((prob_or_le _ c _ _).trans
    (add_le_add (o.underlying_gap hp h) g)).trans (le_of_eq (by ring)))
  apply prob_mono _ _ c
  intro u _ a
  exact or_iff_not_imp_left.mpr fun b k => a ((not_not.mp b).symm.trans k)

lemma RateOrder.underlying_dense (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : 1/2 ≤ p) :
    law true n p (fun R => ¬TwoNeighbors (Under R)) ≤ 1/(n:ℝ) := by
  rw [law_under n p (fun R => ¬TwoNeighbors R)]
  have a : 1/2 ≤ 2*p-p^2 := by nlinarith [hp.2]
  have b := mul_le_mul_of_nonneg_left a o.hn.le
  have c := Set.Ioo_subset_Icc_self (under_open hp)
  have e := o.high_degree false c (by linarith only [b,o.big,o.bulk,o.pos])
  unfold law
  simp only [two_neighbors_net,prob_not]
  linarith only [e,twoPlus_markov false n c]

theorem TestOrder.dense_fault (o : TestOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : 1/2 ≤ p) : law true n p coreFault ≤ 1732/(n:ℝ) := by
  have g := o.denseTest p ⟨h,hp.2.le⟩
  simp_rw [← no_bad_iff_zero] at g
  have c := Set.Ioo_subset_Icc_self hp
  apply le_trans _ (((prob_or_le _ c _ _).trans
    (add_le_add g (o.underlying_dense hp h))).trans (le_of_eq (by ring)))
  apply prob_mono _ _ c
  intro u _ e
  apply or_iff_not_imp_left.mpr
  intro a b
  have v := not_not.mp a
  rcases e with k|⟨k,j⟩
  · exact k ⟨fun t => ⟨b,v.mp t⟩,fun t => v.mpr t.2⟩
  · exact j (v.mpr (noFold_noBad net_loop k))

end RT
