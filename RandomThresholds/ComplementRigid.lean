module

public import RandomThresholds.UniformResidual

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

/-- Dense graph rigidity needs to exclude two isolates of the complement. -/
lemma ProfileOrder.flipped_rigidity (o : ProfileOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) :
    |law false n (1-p) Rigid - A (n*p-L n)*transition n (n*p) 0| ≤ 100*secondCost n := by
  have c := Set.Ioo_subset_Icc_self hp
  have j := Set.Ioo_subset_Icc_self (flip_open hp)
  have f := o.transition_unit (n*p) (δ:=0) le_rfl
  have a := A_unit (n*p-L n)
  have y := law_bounds false n j
  have r := o.cost_pos
  rw [abs_le]
  by_cases g : n*p < 99/100*L n
  · have t := (o.low_range (d:=false) hp (by rw [trial_G];exact g.le)).few_below_rate
      (by rw [trial_G];exact g.le)
    have u : law false n (1-p) Asym ≤ law false n p FewIsolates := by
      rw [← law_asym_flip]
      exact prob_mono _ _ c fun _ _ v => asym_few v
    rw [transition,ite_eq_left g,mul_zero]
    constructor <;> linarith only [t,u,y.nn,y.fst,r,o.cost_sym]
  push Not at g
  rcases le_total (n*p) (24*L n) with e|e
  · have t : RateRange false n p := ⟨o.size,o.large,hp,e⟩
    have v := t.joint_power o.toRateOrder (by rwa [trial_G])
    rw [trial_G,abs_le] at v
    have b : Band n p := ⟨by linarith only [g,o.pos],by linarith only [e,o.big,o.pos]⟩
    have k := o.complement_rigid_lower hp h b
    constructor <;> linarith only [v.1,v.2,k,o.cost_sym,cost_band n,complement_rigid_joint n c,r]
  · have k := abs_le.mp (o.complement_core hp h)
    have t := o.asym_late false hp h e
    rw [law_asym_flip] at t
    have u : 1-A (n*p-L n) ≤ symRate n :=
      A_above_error.trans (exp_le_exp.mpr (by linarith only [e,o.pos]))
    have w := product_gap f a
    have q := o.late_transition (D:=n*p) (δ:=0) (by linarith only [e,o.pos]) zero_le_one
    constructor
    · linarith only [k.1,t,y.low,w.1,pow_nonneg j.1 (n.choose 2),o.cost_sym,r]
    · linarith only [(law_unit false n j Rigid).2,u,w.2,q,o.cost_inv,o.cost_sym,r]

def graphJoint (n : ℕ) (p : ℝ) :=
  if p ≤ 1/2 then transition n (n*p) 1
  else A (n*(1-p)-L n)*transition n (n*(1-p)) 0

theorem ProfileOrder.graph_joint (o : ProfileOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law false n p Rigid - graphJoint n p| ≤ 100*secondCost n := by
  rw [graphJoint]
  split
  · rename_i h
    have a := abs_le.mp (o.direct_core hp (by linarith))
    have u := o.rigid_sparse_gap false hp h
    have b := (law_bounds false n (Set.Ioo_subset_Icc_self hp)).snd
    rw [abs_le]
    constructor <;> linarith only [a.1,a.2,u,b,o.cost_sym,o.cost_pos]
  · rename_i h
    have a := o.flipped_rigidity (flip_open hp) (by linarith)
    rwa [sub_sub_cancel] at a

theorem ProfileOrder.digraph_joint (o : ProfileOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law true n p Rigid - transition n (2*n*p) 1*A (2*(n*(1-p))-L n)| ≤
      83*secondCost n := by
  have c := Set.Ioo_subset_Icc_self hp
  have f := o.transition_unit (2*n*p) zero_le_one
  have g := A_unit (2*(n*(1-p))-L n)
  rw [abs_le]
  rcases le_total p (1/2) with h|h
  · have a := abs_le.mp (o.sparse_transfer hp h)
    have b := o.rigid_sparse_gap true hp h
    have y := product_gap f g
    have e := (o.dense_factors h).2
    constructor <;> linarith only [a.1,a.2,b,(law_bounds true n c).snd,y.1,y.2,e,o.cost_sym,o.cost_pos]
  · have b := abs_le.mp (o.dense_rigid_cost hp h)
    have y := product_gap g f
    have e := o.late_transition (D:=2*n*p) (δ:=1) (by linarith only [o.half_order h]) le_rfl
    constructor <;> linarith only [b.1,b.2,y.1,y.2,e,o.cost_inv,o.cost_pos]

end RT
