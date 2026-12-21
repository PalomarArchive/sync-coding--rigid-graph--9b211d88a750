module

public import RandomThresholds.SecondGraph

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateOrder.sym_sq_inv (o : RateOrder n) : symRate n ≤ 1/L n^2 := by
  rw [le_div_iff₀ (pow_pos o.pos 2),mul_comm]
  exact o.pow (by decide)

lemma second_residual (a : ℝ) : Tendsto (fun n => L n*(a*(1/L n^2))) atTop (𝓝 0) := by
  apply (tendsto_const_nhds (x:=a) |>.div_atTop log_top).congr'
  filter_upwards [rate_order_eventual] with n o
  change a/L n = _
  have := o.pos
  field_simp

theorem directed_second_order {p : ℕ → ℝ} (hp : Valid p) {c : ℝ}
    (h : Tendsto (fun n => 2*n*p n-K n) atTop (𝓝 c)) :
    Tendsto (fun n => L n * (F (2*n*p n-K₂ n) - law true n (p n) Core))
      atTop (𝓝 ((c+1)*slopeF c)) := by
  have e := within_critical (D:=fun n => 2*n*p n) h
  have g : ∀ᶠ n in atTop, RateRange true n (p n) := by
    filter_upwards [rate_order_eventual,e] with n o a
    exact ⟨o.size,o.large,hp n,by linarith only [a.2,o.pos]⟩
  have t := proxy_transfer (D:=fun n => 2*n*p n)
    (f:=fun n => prob (edges true n) (p n) (twoPlus true)) (δ:=1) h (by
      filter_upwards [rate_order_eventual,e,g] with n o a r
      have y := (r.precise_pair o (by rw [trial_D];exact a.1)).1
      rwa [trial_D] at y) (second_residual 2)
  have w : Tendsto (fun n => n*underRate p n-K n) atTop (𝓝 c) := by
    have j := under_shift_window hp (c:=c) (by unfold leafShift sizeMean; simpa [b] using h)
    unfold leafShift sizeMean at j
    simpa [b] using j
  have k := (graph_second_order hp.underRate w).1
  have u := k.add (second_residual 1)
  have l := t.sub (second_residual 4)
  rw [add_zero] at u
  rw [sub_zero] at l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  · filter_upwards [rate_order_eventual,e] with n o a
    have j : law true n (p n) Core - prob (edges true n) (p n) (twoPlus true) ≤
        4*symRate n := (prob_cost _ (hp.closed n) _ _).trans (o.rare_rate (hp.closed n) a.1)
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ o.pos.le
    linarith only [j,o.sym_sq_inv]
  · filter_upwards [rate_order_eventual,g] with n o r
    have y := (r.budget.2.2.trans (sym_rate_four o.large)).trans o.sym_sq_inv
    rw [trial_D] at y
    have v : n*underRate p n-K₂ n ≤ 2*n*p n-K₂ n := by
      rw [underRate]
      linarith only [mul_nonneg o.hn.le (sq_nonneg (p n))]
    have z := F_lipschitz_up v
    have m : 2*n*p n - n*underRate p n ≤ 1*(1/L n^2) := by
      rw [underRate]
      linarith only [y,mul_nonneg o.hn.le (sq_nonneg (p n))]
    have a : law false n (underRate p n) Core ≤ law true n (p n) Core :=
      (core_transfer n (hp.closed n)).1
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ o.pos.le
    linarith only [z,m,a]

end RT
