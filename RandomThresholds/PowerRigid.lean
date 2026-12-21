module

public import RandomThresholds.PowerCore

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma PowerOrder.dense_rigid_cost (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : 1/2 ≤ p) : |law true n p Rigid - A (2*(n*(1-p))-L n)| ≤ 43*powerCost n := by
  have a := asym_uniform_error true o.size o.large hp
  rw [min_eq_right (by linarith : 1-p ≤ p)] at a
  simp only [b,↓reduceIte,Nat.cast_ofNat,mul_assoc,abs_le] at a
  have g := law_bounds true n (Set.Ioo_subset_Icc_self hp)
  have s := power_pos n
  rw [abs_le]
  refine ⟨?_,by linarith only [g.fst,a.2,power_sym n,s]⟩
  rcases le_total (2*(n*(1-p))) (99/100*L n) with v|v
  · have e := A_below_rate (d:=true) (p:=1-p) (n:=n) (by rwa [trial_D,mul_assoc])
    rw [trial_D,mul_assoc] at e
    linarith only [e,power_sym n,s,g.nn]
  · have e := (abs_le.mp ((o.dense p ⟨h,hp.2.le⟩).trans o.power_order)).1
    linarith only [o.small_dc v,g.low,a.1,power_sym n,e]

lemma PowerOrder.complement_rigid_lower (o : PowerOrder n)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : p ≤ 1/2) (g : Band n p) :
    prob (edges false n) p (jointDegree false) - law false n (1-p) Rigid ≤
      bandPower n + 40*symRate n := by
  have c := Set.Ioo_subset_Icc_self hp
  rw [← law_comp]
  apply (prob_cost _ c _ _).trans
  apply le_trans _ ((prob_or_le _ c _ _).trans
    (add_le_add (o.sharpBand p c g).2 (o.residual_uniform false hp h)))
  apply prob_mono _ _ c
  rintro u _ ⟨⟨j,k⟩,v⟩
  by_cases a : Core (Comp (net false u))
  · exact Or.inr ⟨k,fun y => v (rigid_iff.mpr ⟨(asym_comp net_loop).mpr y,a⟩)⟩
  · exact Or.inl ⟨j,a⟩

lemma PowerOrder.flipped_rigidity (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) :
    |law false n (1-p) Rigid - A (n*p-L n)*transition n (n*p) 0| ≤ 100*powerCost n := by
  have c := Set.Ioo_subset_Icc_self hp
  have j := Set.Ioo_subset_Icc_self (flip_open hp)
  have f := o.transition_unit (n*p) (δ:=0) le_rfl
  have a := A_unit (n*p-L n)
  have y := law_bounds false n j
  have r := power_pos n
  rw [abs_le]
  by_cases g : n*p < 99/100*L n
  · have t := (o.low_range (d:=false) hp (by rw [trial_G];exact g.le)).few_below_rate
      (by rw [trial_G];exact g.le)
    have u : law false n (1-p) Asym ≤ law false n p FewIsolates := by
      rw [← law_asym_flip]
      exact prob_mono _ _ c fun _ _ v => asym_few v
    rw [transition,ite_eq_left g,mul_zero]
    constructor <;> linarith only [t,u,y.nn,y.fst,r,power_sym n]
  push Not at g
  rcases le_total (n*p) (24*L n) with e|e
  · have t : RateRange false n p := ⟨o.size,o.large,hp,e⟩
    have v := t.joint_power o.toRateOrder (by rwa [trial_G])
    rw [trial_G,abs_le] at v
    have b : Band n p := ⟨by linarith only [g,o.pos],by linarith only [e,o.big,o.pos]⟩
    have k := o.complement_rigid_lower hp h b
    constructor <;> linarith only [v.1,v.2,k,power_sym n,power_band n,complement_rigid_joint n c,r]
  · have k := abs_le.mp (o.complement_core hp h)
    have t := o.asym_late false hp h e
    rw [law_asym_flip] at t
    have u : 1-A (n*p-L n) ≤ symRate n :=
      A_above_error.trans (exp_le_exp.mpr (by linarith only [e,o.pos]))
    have w := product_gap f a
    have q := o.late_transition (D:=n*p) (δ:=0) (by linarith only [e,o.pos]) zero_le_one
    constructor
    · linarith only [k.1,t,y.low,w.1,pow_nonneg j.1 (n.choose 2),power_sym n,r]
    · linarith only [(law_unit false n j Rigid).2,u,w.2,q,o.power_inv,power_sym n,r]

theorem PowerOrder.graph_joint (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law false n p Rigid - graphJoint n p| ≤ 100*powerCost n := by
  rw [graphJoint]
  split
  · rename_i h
    have a := abs_le.mp (o.direct_core hp (by linarith))
    have u := o.rigid_sparse_gap false hp h
    have b := (law_bounds false n (Set.Ioo_subset_Icc_self hp)).snd
    rw [abs_le]
    constructor <;> linarith only [a.1,a.2,u,b,power_sym n,power_pos n]
  · rename_i h
    have a := o.flipped_rigidity (flip_open hp) (by linarith)
    rwa [sub_sub_cancel] at a

theorem PowerOrder.digraph_joint (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law true n p Rigid - transition n (2*n*p) 1*A (2*(n*(1-p))-L n)| ≤
      83*powerCost n := by
  have c := Set.Ioo_subset_Icc_self hp
  have f := o.transition_unit (2*n*p) zero_le_one
  have g := A_unit (2*(n*(1-p))-L n)
  rw [abs_le]
  rcases le_total p (1/2) with h|h
  · have a := abs_le.mp (o.sparse_transfer hp h)
    have b := o.rigid_sparse_gap true hp h
    have y := product_gap f g
    have e := (o.dense_factors h).2
    constructor <;> linarith only [a.1,a.2,b,(law_bounds true n c).snd,y.1,y.2,e,power_sym n,power_pos n]
  · have b := abs_le.mp (o.dense_rigid_cost hp h)
    have y := product_gap g f
    have e := o.late_transition (D:=2*n*p) (δ:=1) (by linarith only [o.half_order h]) le_rfl
    constructor <;> linarith only [b.1,b.2,y.1,y.2,e,o.power_inv,power_pos n]

end RT
