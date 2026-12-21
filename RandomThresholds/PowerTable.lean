module

public import RandomThresholds.PowerRigid

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

theorem PowerOrder.directed_core (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law true n p Core - transition n (2*n*p) 1*Dcore (n*(1-p))| ≤ 44*powerCost n := by
  have f := o.transition_unit (2*n*p) zero_le_one
  have g := dc_unit (mul_nonneg o.hn.le (sub_nonneg.mpr hp.2.le))
  rw [abs_le]
  rcases le_total p (1/2) with h|h
  · have a := abs_le.mp (o.sparse_transfer hp h)
    have u := product_gap f g
    constructor <;> linarith only [a.1,a.2,u.1,u.2,(o.dense_factors h).1,power_sym n]
  · have a := abs_le.mp ((o.dense p ⟨h,hp.2.le⟩).trans o.power_order)
    have u := product_gap g f
    have e := o.late_transition (D:=2*n*p) (δ:=1) (by linarith only [o.half_order h]) le_rfl
    constructor <;> linarith only [a.1,a.2,u.1,u.2,e,power_pos n,o.power_inv]

/-- Additional uniform approximation. Only the dense graph rigidity entry differs
from ImprovedTableWithin. It requires at most one isolate in the complement. -/
def PowerTableWithin (n : ℕ) (r ε : ℝ) : Prop :=
  let z := n*min r (1-r)
  let g := transition n z (graphShift r)
  let d := transition n (2*n*r) 1
  let t := n*(1-r)
  |law false n r Asym - A (z-L n)| < ε ∧
  |law true n r Asym - A (2*z-L n)| < ε ∧
  |law false n r Core - (g+r^(n.choose 2))| < ε ∧
  |law true n r Core - d * Dcore t| < ε ∧
  |law false n r Rigid - graphJoint n r| < ε ∧
  |law true n r Rigid - d * A (2*t-L n)| < ε

theorem PowerOrder.table (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    {ε : ℝ} (hε : 100*powerCost n < ε) : PowerTableWithin n p ε := by
  have s := power_pos n
  have g := asym_uniform_error false o.size o.large hp
  have d := asym_uniform_error true o.size o.large hp
  simp [b,mul_assoc] at g d
  exact ⟨g.trans_lt (by linarith only [power_sym n,s,hε]),
    d.trans_lt (by linarith only [power_sym n,s,hε]),
    (o.graph_transition hp).trans_lt (by linarith only [s,hε]),
    (o.directed_core hp).trans_lt (by linarith only [s,hε]),
    (o.graph_joint hp).trans_lt hε,
    (o.digraph_joint hp).trans_lt (by linarith only [s,hε])⟩

theorem uniform_power_table {c ε : ℝ} (hc : c < 1/100) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1, PowerTableWithin n p (ε/(n:ℝ)^c) := by
  have g := (powerCost_polynomial hc).const_mul 100
  rw [mul_zero] at g
  filter_upwards [power_order_eventual,g.eventually (gt_mem_nhds he)] with n o e
  intro p hp
  apply o.table hp
  rw [Real.rpow_def_of_pos o.hn,mul_comm (log _),lt_div_iff₀ (exp_pos _)]
  change 100*powerCost n*exp (c*L n) < ε
  linarith only [e]

theorem power_table_example :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1, PowerTableWithin n p (1/(n:ℝ)^(1/200:ℝ)) :=
  uniform_power_table (by norm_num) zero_lt_one

end RT
