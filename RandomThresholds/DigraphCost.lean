module

public import RandomThresholds.GraphRate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma F_derivative (x : ℝ) : HasDerivAt F (F x * exp (-x)) x := by
  unfold F
  simpa using ((((hasDerivAt_id' x).neg).exp).neg).exp

lemma F_lipschitz_up {x y : ℝ} (h : x ≤ y) : F y - F x ≤ y-x := by
  rcases h.eq_or_lt with rfl|v
  · simp
  obtain ⟨t,_,g⟩ := exists_hasDerivAt_eq_slope F (fun t => F t * exp (-t))
    v curveF.cont.continuousOn (fun t _ => F_derivative t)
  have b : F t*exp (-t) ≤ 1 := by
    have e := exp_neg_bound (exp_pos (-t))
    simpa only [F,div_mul_cancel₀ _ (exp_pos _).ne'] using
      mul_le_mul_of_nonneg_right e (exp_pos (-t)).le
  rw [← (eq_div_iff (sub_pos.mpr v).ne').mp g]
  exact mul_le_of_le_one_left (sub_nonneg.mpr h) b

lemma RateOrder.under_cost (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    F (2*n*p-K n) - F (n*(2*p-p^2)-K n) ≤ slowRate n := by
  have a := hp.1
  have b := hp.2
  have c := o.hn
  rcases le_total (n*p) (24*L n) with g|g
  · have h : RateRange false n p := ⟨o.size,o.large,hp,g⟩
    have e := (h.budget.2.2.trans (sym_rate_four o.large)).trans o.sym_le
    rw [trial_G] at e
    apply (F_lipschitz_up (by linarith only [mul_nonneg c.le (sq_nonneg p)])).trans
    linarith only [e]
  · have e := mul_le_mul_of_nonneg_left (show p ≤ 2*p-p^2 by nlinarith) c.le
    have y := o.F_upper_tail (D:=n*(2*p-p^2)) (by linarith only [g,e,o.pos])
    linarith only [y,o.inv_le,(F_unit (2*n*p-K n)).2]

lemma RateOrder.rare_rate (o : RateOrder n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hd : 99/100*L n ≤ 2*n*p) :
    prob (edges true n) p rareCore ≤ 4*symRate n := by
  have h := hp.1
  have a := o.hn
  have t : 0 < (n:ℝ)*p/2 := by linarith only [hd,o.pos]
  have v : n*p*exp (-(n*p/2)) ≤ 2 := by
    apply (mul_le_mul_of_nonneg_left (exp_neg_bound t) (by positivity)).trans
    rw [← mul_div_assoc,div_le_iff₀ t]
    linarith
  have w : n*exp (-5/2*n*p+6*p) ≤ symRate n := by
    nth_rw 1 [← exp_L (show 0 < n by have := o.size;omega)]
    rw [← exp_add,symRate,exp_le_exp]
    linarith only [hd,o.large,hp.2]
  apply (rare_core_bound o.order2 hp).trans
  apply (mul_le_mul_of_nonneg_left (pow_absent hp _) (by positivity)).trans
  calc
    _ = 2*(n*p*exp (-(n*p/2)))*(n*exp (-5/2*n*p+6*p)) := by
      push_cast [Nat.cast_sub o.order2]
      rw [show -p*(3*((n:ℝ)-2)) = -(n*p/2)+(-5/2*n*p+6*p) by ring,exp_add]
      ring
    _ ≤ 2*2*symRate n :=
      mul_le_mul (mul_le_mul_of_nonneg_left v (by norm_num)) w (by positivity) (by norm_num)
    _ = _ := by ring

end RT
