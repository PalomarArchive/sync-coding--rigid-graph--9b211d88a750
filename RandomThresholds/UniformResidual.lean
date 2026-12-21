module

public import RandomThresholds.JointPower

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateOrder.asym_late (o : RateOrder n) (d : Bool) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) (g : 24*L n ≤ n*p) : 1-law d n p Asym ≤ 2*symRate n := by
  have v : 6*L n ≤ n*p*(1-p) := by
    have a := mul_le_mul_of_nonneg_left h (mul_pos o.hn hp.1).le
    linarith only [a,g,o.pos]
  have a := (central_asym_bound d (Set.Ioo_subset_Icc_self hp)
    (by have := o.size; omega) v).trans (geo_error_bound o.order2)
  change prob (edges d n) p (fun u => ¬Asym (net d u)) ≤ _ at a
  rw [prob_not] at a
  change 1-law d n p Asym ≤ _ at a
  rw [show (2:ℝ)/n = 2*(1/(n:ℝ)) by ring] at a
  linarith only [a,o.inv]

theorem RateOrder.residual_uniform (o : RateOrder n) (d : Bool)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : p ≤ 1/2) :
    law d n p ResidualSym ≤ 40*symRate n := by
  have c := Set.Ioo_subset_Icc_self hp
  have s := symRate_pos n
  rcases le_total (n*p) (24*L n) with g|g
  · have t : RateRange d n p := ⟨o.size,o.large,hp,g⟩
    rcases le_total (trialMean d n p) (99/100*L n) with a|a
    · rw [residual_probability]
      exact (sub_le_self _ (law_unit _ _ c Asym).1).trans (t.few_below_rate a)
    · linarith only [t.residual a,s]
  · rw [residual_probability]
    linarith only [o.asym_late d hp h g,(law_unit d n c FewIsolates).2,s]

theorem RateOrder.rigid_sparse_gap (o : RateOrder n) (d : Bool)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : p ≤ 1/2) :
    law d n p Core - law d n p Rigid ≤ 40*symRate n := by
  have c := Set.Ioo_subset_Icc_self hp
  apply le_trans _ (o.residual_uniform d hp h)
  apply (prob_cost _ c _ _).trans
  apply prob_mono _ _ c
  intro u _ g
  exact ⟨fun i _ hi _ => (core_no_iso o.order2 net_loop g.1 i hi).elim,
    fun a => g.2 (rigid_iff.mpr ⟨a,g.1⟩)⟩

lemma complement_core_j {u : Finset (Edge n)} (hu : u ⊆ edges false n)
    (h : Core (Comp (net false u))) : J false u = 0 := by
  rw [← net_comp] at h
  have a := graph_core_complement h
  rwa [Finset.sdiff_sdiff_eq_self hu] at a

lemma complement_rigid_joint (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    law false n (1-p) Rigid ≤ prob (edges false n) p (jointDegree false) := by
  rw [← law_comp]
  apply prob_mono _ _ hp
  intro u hu a
  have g := rigid_iff.mp a
  exact ⟨complement_core_j hu g.2,asym_few ((asym_comp net_loop).mp g.1)⟩

lemma ProfileOrder.complement_rigid_lower (o : ProfileOrder n)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : p ≤ 1/2) (g : Band n p) :
    prob (edges false n) p (jointDegree false) - law false n (1-p) Rigid ≤
      bandError n + 40*symRate n := by
  have c := Set.Ioo_subset_Icc_self hp
  rw [← law_comp]
  apply (prob_cost _ c _ _).trans
  apply le_trans _ ((prob_or_le _ c _ _).trans
    (add_le_add (o.precise p c g).2 (o.residual_uniform false hp h)))
  apply prob_mono _ _ c
  rintro u _ ⟨⟨j,k⟩,v⟩
  by_cases a : Core (Comp (net false u))
  · exact Or.inr ⟨k,fun y => v (rigid_iff.mpr ⟨(asym_comp net_loop).mpr y,a⟩)⟩
  · exact Or.inl ⟨j,a⟩

end RT
