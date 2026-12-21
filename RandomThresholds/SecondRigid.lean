module

public import RandomThresholds.SecondDirected

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

/-- Near either degree transition, rigidity and coreness differ by o(1/L). -/
theorem rigid_core_second (d : Bool) {p : ℕ → ℝ} (hp : Valid p) {c : ℝ}
    (h : Tendsto (fun n => b d*n*min (p n) (1-p n)-K n) atTop (𝓝 c)) :
    Tendsto (fun n => L n * (law d n (p n) Core - law d n (p n) Rigid))
      atTop (𝓝 0) := by
  have g := ((h.neg.rexp.pow 2).div_atTop log_top).add (second_residual 40)
  rw [add_zero] at g
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g
  · filter_upwards [rate_order_eventual] with n o
    exact mul_nonneg o.pos.le (sub_nonneg.mpr (law_bounds d n (hp.closed n)).snd)
  filter_upwards [rate_order_eventual] with n o
  let D := (b d:ℝ)*n*min (p n) (1-p n)
  have e : exp (-(D-K n))^2/L n = L n*exp (-(D-L n))^2 := by
    rw [K,show -(D-(L n+log (L n))) = log (L n)+ -(D-L n) by ring,exp_add,exp_log o.pos]
    have := o.pos
    field_simp
  change _ ≤ exp (-(D-K n))^2/L n + L n*(40*(1/L n^2))
  rw [e,← mul_add]
  apply mul_le_mul_of_nonneg_left _ o.pos.le
  have a : -(40*symRate n) ≤ law d n (p n) Asym - A (D-L n) :=
    (abs_le.mp (asym_uniform_error d o.size o.large (hp n))).1
  linarith only [a,(law_bounds d n (hp.closed n)).low,A_above_square (D-L n),o.sym_sq_inv]

theorem rigid_second_transfer (d : Bool) {p : ℕ → ℝ} (hp : Valid p) {a c : ℝ}
    (h : Tendsto (fun n => b d*n*min (p n) (1-p n)-K n) atTop (𝓝 c))
    {f : ℕ → ℝ} (g : Tendsto (fun n => L n*(f n - law d n (p n) Core)) atTop (𝓝 a)) :
    Tendsto (fun n => L n*(f n - law d n (p n) Rigid)) atTop (𝓝 a) := by
  have v := g.add (rigid_core_second d hp h)
  rw [add_zero] at v
  exact v.congr' (Eventually.of_forall fun n => by dsimp only;ring)

end RT
