module

public import RandomThresholds.SmoothGraph

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateOrder.shift_mul (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |transition n (2*n*p) 1*x - proxy n (2*n*p) 1*x| ≤ symRate n := by
  rw [← sub_mul,abs_mul,abs_of_nonneg hx.1,abs_sub_comm]
  exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans
    (o.proxy_one_diff (by have := hp.1; positivity))

/-- Product approximants with no switches, minima or indicator functions. -/
def SmoothTableWithin (n : ℕ) (r ε : ℝ) : Prop :=
  let s := n*r
  let t := n*(1-r)
  let d := proxy n (2*s) 1
  |law false n r Asym - A (s-L n)*A (t-L n)| < ε ∧
  |law true n r Asym - A (2*s-L n)*A (2*t-L n)| < ε ∧
  |law false n r Core - graphSmoothCore n r| < ε ∧
  |law true n r Core - d * Dcore t| < ε ∧
  |law false n r Rigid - graphSmoothRigid n r| < ε ∧
  |law true n r Rigid - d * A (2*t-L n)| < ε

theorem PowerOrder.smooth_table (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    {ε : ℝ} (hε : 104*powerCost n < ε) : SmoothTableWithin n p ε := by
  have s := power_pos n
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
  exact ⟨g.trans_lt (by linarith only [power_sym n,s,hε]),
    d.trans_lt (by linarith only [power_sym n,s,hε]),
    u.trans_lt (by linarith only [s,hε]),
    e.trans_lt (by linarith only [power_sym n,s,hε]), v.trans_lt hε,
    f.trans_lt (by linarith only [power_sym n,s,hε])⟩

theorem uniform_smooth_table {c ε : ℝ} (hc : c < 1/100) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1, SmoothTableWithin n p (ε/(n:ℝ)^c) := by
  have g := (powerCost_polynomial hc).const_mul 104
  rw [mul_zero] at g
  filter_upwards [power_order_eventual,g.eventually (gt_mem_nhds he)] with n o e
  intro p hp
  apply o.smooth_table hp
  rw [Real.rpow_def_of_pos o.hn,mul_comm (log _),lt_div_iff₀ (exp_pos _)]
  change 104*powerCost n*exp (c*L n) < ε
  linarith only [e]

end RT
