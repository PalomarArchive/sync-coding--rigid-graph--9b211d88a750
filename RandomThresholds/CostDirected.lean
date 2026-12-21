module

public import RandomThresholds.CostLocal

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {x : ℝ}

theorem CostOrder.underlying_gap (o : CostOrder n x) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) :
    law true n p (fun R => ¬(Core (Under R) ↔ Core R)) ≤ 84*x := by
  have g := o.direct_core (under_open hp) (under_sparse_max h)
  unfold law
  rw [implication_disagreement _ _ (fun u => Core (Under (net true u))) _
    (fun _ => core_of_under)]
  change law true n p Core - law true n p (fun R => Core (Under R)) ≤ _
  rw [law_under]
  linarith only [(abs_le.mp g).1,(abs_le.mp (o.sparse_transfer hp h)).2,
    o.under_transition hp,o.sym]

lemma CostOrder.graph_degree_gap (o : CostOrder n x) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 3/4) :
    law false n p (fun R => ¬(Core R ↔ TwoNeighbors R)) ≤ 80*x := by
  unfold law
  simp only [two_neighbors_net]
  rw [implication_disagreement _ _ _ _ (fun _ => graph_core_twoPlus o.order3)]
  change prob (edges false n) p (twoPlus false) - law false n p Core ≤ _
  have e := o.twoPlus_cost false hp
  rw [trial_G] at e
  linarith only [e,(abs_le.mp (o.direct_core hp h)).1,o.sym]

theorem CostOrder.underlying_degree_gap (o : CostOrder n x) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) :
    law true n p (fun R => ¬(Core R ↔ TwoNeighbors (Under R))) ≤ 164*x := by
  have g := o.graph_degree_gap (under_open hp) (under_sparse_max h)
  rw [← law_under] at g
  have c := Set.Ioo_subset_Icc_self hp
  apply le_trans _ (((prob_or_le _ c _ _).trans
    (add_le_add (o.underlying_gap hp h) g)).trans (le_of_eq (by ring)))
  apply prob_mono _ _ c
  intro u _ a
  exact or_iff_not_imp_left.mpr fun b k => a ((not_not.mp b).symm.trans k)

theorem CostOrder.dense_fault (o : CostOrder n x) (hp : p ∈ Set.Ioo (0:ℝ) 1)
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

theorem CostOrder.sparse_fold_gap (o : CostOrder n x) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) : prob (edges true n) p (FoldGap true) ≤ 47*x := by
  have c := Set.Ioo_subset_Icc_self hp
  rw [fold_gap_eq]
  rcases le_total (trialMean true n p) (99/100*L n) with e|e
  · linarith only [o.noFold_low hp e,(law_unit true n c Core).1,o.sym,o.positive]
  have a := (abs_le.mp (o.power_pair hp e).1).2
  rw [trial_D] at a e
  have g : law true n p NoFold - prob (edges true n) p (twoPlus true) ≤ 4*symRate n :=
    (prob_cost _ c _ _).trans (o.rare_fold_rate c e)
  linarith only [g,a,(abs_le.mp (o.sparse_transfer hp h)).1,o.sym]

theorem CostOrder.sparse_fault (o : CostOrder n x) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) : law true n p coreFault ≤ 211*x := by
  have c := Set.Ioo_subset_Icc_self hp
  apply le_trans _ (((prob_or_le _ c _ _).trans
    (add_le_add (o.underlying_degree_gap hp h) (o.sparse_fold_gap hp h))).trans
    (le_of_eq (by ring)))
  apply prob_mono _ _ c
  rintro u _ (a|b)
  · exact Or.inl fun k => a ⟨fun t => ⟨k.mp t,noFold_noBad net_loop (core_noFold net_loop t)⟩,
      fun t => k.mpr t.1⟩
  · exact Or.inr b

theorem CostOrder.core_fault (o : CostOrder n x) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (d : Bool) : law d n p coreFault ≤ 216*x := by
  cases d
  · exact o.graph_fault hp
  rcases le_total p (1/2) with h|h
  · exact (o.sparse_fault hp h).trans (by linarith only [o.positive])
  · have v : (1732:ℝ)/n ≤ 27131/n := by gcongr; norm_num
    exact (o.dense_fault hp h).trans (v.trans
      (o.high_density.trans (by linarith only [o.positive])))

lemma CostOrder.asym_price (o : CostOrder n x) (d : Bool) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    law d n p (fun R => ¬(Asym R ↔ LocalAsym R)) ≤ 40*x := by
  apply (asym_test_error d (Set.Ioo_subset_Icc_self hp)).trans
  have a : min p (1-p) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨lt_min hp.1 (flip_open hp).1,(min_le_left _ _).trans_lt hp.2⟩
  exact (o.residual_uniform d a (by
    linarith only [min_le_left p (1-p),min_le_right p (1-p)])).trans (by linarith only [o.sym])

theorem CostOrder.certificate_faults (o : CostOrder n x) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (d : Bool) : law d n p (fun R => ¬TestCertificate R) ≤ 256*x := by
  have c := Set.Ioo_subset_Icc_self hp
  apply le_trans _ (((prob_or_le _ c _ _).trans
    (add_le_add (o.asym_price d hp) (o.core_fault hp d))).trans (le_of_eq (by ring)))
  apply prob_mono _ _ c
  intro u _ e
  exact or_iff_not_imp_left.mpr fun a =>
    by_contra fun b => e (certificate_of_tests net_loop (not_not.mp a) b)

theorem CostOrder.certificate (o : CostOrder n x) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (d : Bool) : 1-256*x ≤ law d n p TestCertificate := by
  have g := o.certificate_faults hp d
  unfold law at *
  rw [prob_not] at g
  linarith only [g]

end RT
