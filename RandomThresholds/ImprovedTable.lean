module

public import RandomThresholds.BiasProfile

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

/-- Nonlinear degree correction at the same parameters as the original table. -/
def ImprovedTableWithin (n : ℕ) (r ε : ℝ) : Prop :=
  let z := n*min r (1-r)
  let g := transition n z (graphShift r)
  let d := transition n (2*n*r) 1
  let t := n*(1-r)
  |law false n r Asym - A (z-L n)| < ε ∧
  |law true n r Asym - A (2*z-L n)| < ε ∧
  |law false n r Core - (g+r^(n.choose 2))| < ε ∧
  |law true n r Core - d * Dcore t| < ε ∧
  |law false n r Rigid - g| < ε ∧
  |law true n r Rigid - d * A (2*t-L n)| < ε

theorem ProfileOrder.improved (o : ProfileOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    {ε : ℝ} (hε : 129*overlapCost n < ε) : ImprovedTableWithin n p ε := by
  have s := o.overlap_pos
  have v := second_le_overlap n
  have g := asym_uniform_error false o.size o.large hp
  have d := asym_uniform_error true o.size o.large hp
  simp [b,mul_assoc] at g d
  exact ⟨g.trans_lt (by linarith only [o.cost_sym,v,s,hε]),
    d.trans_lt (by linarith only [o.cost_sym,v,s,hε]),
    (o.graph_transition hp).trans_lt (by linarith only [v,s,hε]),
    (o.directed_transition hp).1.trans_lt (by linarith only [v,s,hε]),
    (o.graph_rigid_transition hp).trans_lt (by linarith only [s,hε]),
    (o.directed_transition hp).2.trans_lt hε⟩

/-- For every ε > 0 the six errors of the nonlinear approximation are
simultaneously below ε/log n, uniformly in the parameter. -/
theorem uniform_improved_table {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1, ImprovedTableWithin n p (ε/L n) := by
  have g := overlapCost_scaled.const_mul 129
  rw [mul_zero] at g
  filter_upwards [profile_order_eventual,g.eventually (gt_mem_nhds he)] with n o e
  intro p hp
  apply o.improved hp
  rw [lt_div_iff₀ o.pos]
  linarith only [e]

end RT
