module

public import RandomThresholds.CostRigid

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {x : ℝ}

theorem CostOrder.directed_core (o : CostOrder n x) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law true n p Core - transition n (2*n*p) 1*Dcore (n*(1-p))| ≤ 44*x := by
  have f := o.transition_unit (2*n*p) zero_le_one
  have g := dc_unit (mul_nonneg o.hn.le (sub_nonneg.mpr hp.2.le))
  rw [abs_le]
  rcases le_total p (1/2) with h|h
  · have a := abs_le.mp (o.sparse_transfer hp h)
    have u := product_gap f g
    constructor <;> linarith only [a.1,a.2,u.1,u.2,(o.dense_factors h).1,o.sym]
  · have a := abs_le.mp ((o.dense p ⟨h,hp.2.le⟩).trans o.high_density)
    have u := product_gap g f
    have e := o.late_transition (D:=2*n*p) (δ:=1) (by linarith only [o.half_order h]) le_rfl
    constructor <;> linarith only [a.1,a.2,u.1,u.2,e,o.positive,o.inverse]

theorem CostOrder.table (o : CostOrder n x) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    {ε : ℝ} (hε : 100*x < ε) : PowerTableWithin n p ε := by
  have s := o.positive
  have g := asym_uniform_error false o.size o.large hp
  have d := asym_uniform_error true o.size o.large hp
  simp [b,mul_assoc] at g d
  exact ⟨g.trans_lt (by linarith only [o.sym,s,hε]),
    d.trans_lt (by linarith only [o.sym,s,hε]),
    (o.graph_transition hp).trans_lt (by linarith only [s,hε]),
    (o.directed_core hp).trans_lt (by linarith only [s,hε]),
    (o.graph_joint hp).trans_lt hε,
    (o.digraph_joint hp).trans_lt (by linarith only [s,hε])⟩

theorem CostOrder.smooth_graph (o : CostOrder n x) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law false n p Core - graphSmoothCore n p| ≤ 92*x ∧
    |law false n p Rigid - graphSmoothRigid n p| ≤ 104*x := by
  have a := abs_le.mp (o.graph_transition hp)
  have b := abs_le.mp (o.graph_joint hp)
  have u := abs_le.mp (o.smooth_core_shift hp)
  have v := abs_le.mp (o.smooth_rigid_shift hp)
  rw [abs_le,abs_le]
  exact ⟨by constructor <;> linarith only [a.1,a.2,u.1,u.2,o.sym],
    by constructor <;> linarith only [b.1,b.2,v.1,v.2,o.sym]⟩

theorem CostOrder.smooth_table (o : CostOrder n x) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    {ε : ℝ} (hε : 104*x < ε) : SmoothTableWithin n p ε := by
  have s := o.positive
  have g := o.asym_product hp false
  have d := o.asym_product hp true
  rw [trial_G,trial_G] at g
  rw [trial_D,trial_D,mul_assoc,mul_assoc 2] at d
  have a := o.shift_mul hp (dc_unit (mul_pos o.hn (flip_open hp).1).le)
  have b := o.shift_mul hp (A_unit (2*(n*(1-p))-L n))
  have e := (abs_sub_le _ _ _).trans (add_le_add (o.directed_core hp) a)
  have f := (abs_sub_le _ _ _).trans (add_le_add (o.digraph_joint hp) b)
  rw [mul_assoc 2] at e f
  obtain ⟨u,v⟩ := o.smooth_graph hp
  exact ⟨g.trans_lt (by linarith only [o.sym,s,hε]),
    d.trans_lt (by linarith only [o.sym,s,hε]),
    u.trans_lt (by linarith only [s,hε]),
    e.trans_lt (by linarith only [o.sym,s,hε]), v.trans_lt hε,
    f.trans_lt (by linarith only [o.sym,s,hε])⟩

end RT
