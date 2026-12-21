module

public import RandomThresholds.LeafSandwich

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateOrder.F_eq (o : RateOrder n) (D : ℝ) :
    F (D-K n) = exp (-(L n*exp (-(D-L n)))) := by
  rw [F,K,show -(D-(L n + log (L n))) = log (L n) + -(D-L n) by ring,
    exp_add, exp_log o.pos]

lemma RateOrder.F_small (o : RateOrder n) {D : ℝ} (h : D ≤ L n) :
    F (D-K n) ≤ 1/L n := by
  rw [o.F_eq]
  have a : 1 ≤ exp (-(D-L n)) := one_le_exp_iff.mpr (by linarith)
  exact (exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_right o.pos.le a))).trans
    (exp_neg_bound o.pos)

lemma RateOrder.window_rate (o : RateOrder n) {D m : ℝ} (lo : 99/100*L n ≤ D)
    (hi : D ≤ 48*L n) (a : (D-2)*exp (-(D-L n)) ≤ m)
    (b : m ≤ (D+3)*exp (-(D-L n))) :
    |exp (-m) - F (D-K n)| ≤ 10*slowRate n := by
  have l := o.large
  have ll := o.ll
  have t := o.pos
  rw [o.F_eq]
  set x := exp (-(D-L n))
  have hx : 0 < x := exp_pos _
  have k : L n/2*x ≤ m := (mul_le_mul_of_nonneg_right (by linarith) hx.le).trans a
  have g : L n/2*x ≤ min m (L n*x) :=
    le_min k (mul_le_mul_of_nonneg_right (by linarith) hx.le)
  have f : 0 < L n/2*x := by positivity
  have c := o.scale
  have u := o.slow_pos
  by_cases j : D ≤ L n
  · have r := o.F_small j
    rw [o.F_eq] at r
    have z : 1 ≤ x := one_le_exp_iff.mpr (by linarith)
    have v : exp (-m) ≤ 2*(1/L n) := by
      have w : L n/2 ≤ m := (le_mul_of_one_le_right (by positivity) z).trans k
      refine (exp_le_exp.mpr (neg_le_neg w)).trans ((exp_neg_bound (by positivity)).trans ?_)
      exact le_of_eq (by ring)
    rw [abs_le]
    constructor <;> linarith only [r,c,u,v,exp_pos (-m),exp_pos (-(L n*x))]
  apply (exp_negative_diff _ _).trans
  by_cases z : D ≤ L n+3*log (L n)
  · have v : |m - L n*x| ≤ (3*log (L n)+3)*x := by
      rw [abs_le]
      constructor <;> linarith only [mul_le_mul_of_nonneg_right z hx.le,
        mul_le_mul_of_nonneg_right (le_of_not_ge j) hx.le,
        a,b,hx,mul_pos (show 0 < log (L n) by linarith) hx]
    have w := (exp_le_exp.mpr (neg_le_neg g)).trans (exp_neg_bound f)
    apply (mul_le_mul v w (exp_pos _).le (by positivity)).trans
    rw [slowRate,← mul_div_assoc,mul_one,← mul_div_assoc,div_le_div_iff₀ f t]
    linarith only [mul_le_mul_of_nonneg_right ll (mul_pos t hx).le,mul_pos t hx]
  · have v : x ≤ 1/L n^3 := by
      rw [← exp_log t]
      rw [← exp_nat_mul,one_div,← exp_neg]
      apply exp_le_exp.mpr
      norm_num
      linarith
    have w : |m - L n*x| ≤ (48*L n+3)*x := by
      rw [abs_le]
      constructor <;> linarith only [mul_le_mul_of_nonneg_right hi hx.le,b,k,hx,mul_pos t hx]
    have y : exp (-(min m (L n*x))) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    apply (mul_le_mul w y (exp_pos _).le (by positivity)).trans
    rw [mul_one]
    apply (mul_le_mul_of_nonneg_left v (by positivity)).trans
    apply le_trans _ (show 1/L n ≤ 10*slowRate n by linarith)
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) t]
    nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg (L n))]

end RT
