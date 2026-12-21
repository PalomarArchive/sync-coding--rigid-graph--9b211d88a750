module

public import RandomThresholds.Refinement

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma shift_envelope (x : ℝ) :
    |x| * exp (-x) ≤ exp (-x)^2 + 1 := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp x,mul_nonneg (sq_nonneg (exp x)⁻¹) (exp_pos x).le]
  · rw [abs_of_nonpos h]
    linarith only [mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos (-x)).le,exp_pos (-x)]

/-- Uniformly replace the exact finite mean by K times the isolate intensity. -/
lemma RateOrder.refined_window (o : RateOrder n) {D m : ℝ} (lo : 99/100*L n ≤ D)
    (a : (D-2)*exp (-(D-L n)) ≤ m)
    (b : m ≤ (D+3)*exp (-(D-L n))) :
    |exp (-m) - F (D-K₂ n)| ≤ 10*(1/L n) := by
  have l := o.large
  have y := o.pos
  rw [o.F₂_eq]
  set x := exp (-(D-L n))
  have hx : 0 < x := exp_pos _
  have eq : L n*x = exp (-(D-K n)) := by
    rw [K,show -(D-(L n + log (L n))) = log (L n) + -(D-L n) by ring,
      exp_add, exp_log y]
  have z := shift_envelope (D-K n)
  rw [← eq] at z
  have v : |m - K n*x| ≤ (|D-K n|+3)*x := by
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right (le_abs_self (D-K n)) hx.le,
      mul_le_mul_of_nonneg_right (neg_le_abs (D-K n)) hx.le,a,b,hx]
  have g : 9/10*(L n*x) ≤ min m (K n*x) := by
    apply le_min
    · linarith only [a,mul_le_mul_of_nonneg_right
        (show 9/10*L n ≤ D-2 by linarith) hx.le]
    · linarith only [mul_le_mul_of_nonneg_right o.L_le_K hx.le,mul_pos y hx]
  apply (exp_negative_diff _ _).trans
  apply (mul_le_mul v (exp_le_exp.mpr (neg_le_neg g)) (exp_pos _).le (by positivity)).trans
  rw [← mul_div_assoc,mul_one,le_div_iff₀ y]
  linarith only [mul_le_mul_of_nonneg_right z (exp_pos (-(9/10*(L n*x)))).le,
    exp_envelope (mul_pos y hx).le]

lemma RateOrder.residual_fine (o : RateOrder n) : 27131/(n:ℝ) ≤ 1/L n := by
  rw [div_le_div_iff₀ o.hn o.pos,one_mul]
  have v := (mul_le_mul_of_nonneg_left o.inv (sq_nonneg (L n))).trans (o.pow (by decide : 2 ≤ 8))
  rw [← mul_div_assoc,mul_one,div_le_iff₀ o.hn,one_mul] at v
  nlinarith [o.large]

lemma RateOrder.residual_inv (o : RateOrder n) : 1/(n:ℝ) ≤ 1/L n := o.inv.trans o.small

lemma RateOrder.residual_pos (o : RateOrder n) : 0 < 1/L n := one_div_pos.mpr o.pos

end RT
