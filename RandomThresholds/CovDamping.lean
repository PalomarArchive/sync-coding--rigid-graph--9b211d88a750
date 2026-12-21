module

public import RandomThresholds.CovTaylor

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

/-- Leading sparse covariance as a function of the offset from K. -/
def covProfile (x : ℝ) := exp (-x)^2/2 * F x

lemma covProfile_pos (x : ℝ) : 0 < covProfile x := by
  unfold covProfile F
  positivity

lemma covProfile_cont : Continuous covProfile := by unfold covProfile F; fun_prop

lemma covProfile_tail (x : ℝ) : exp (-x)*covProfile x ≤ 3 := by
  have g := pow_div_factorial_le_exp (exp (-x)) (exp_pos _).le 3
  norm_num [Nat.factorial] at g
  rw [covProfile,F,← mul_assoc,exp_neg (exp (-x)),← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [g]

lemma RateOrder.damping_gap (o : RateOrder n) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0:ℝ) 1) (D : ℝ) :
    let t := exp (-(D-K n))
    |(D+δ)*exp (-(D-L n))-t| ≤ slowRate n*(t^2+2*t+1) := by
  let x := D-K n
  let u := K n*exp (-(D-L n))
  let v := (D+δ)*exp (-(D-L n))
  have l := o.pos
  have a := exp_pos (-x)
  have s := o.slow_pos
  have t : L n * exp (-(D-L n)) = exp (-x) := o.t_scale D
  have e : L n*(v-u) = (x+δ)*exp (-x) := by
    rw [← t]
    unfold x v u
    ring
  have eu : |u-exp (-x)| = slowRate n*exp (-x) := by
    have g : u-exp (-x) = slowRate n*exp (-x) := by
      rw [← t]
      unfold u slowRate K
      field_simp
      ring
    rw [g,abs_of_pos (mul_pos s a)]
  have ev : |v-u| ≤ slowRate n*(exp (-x)^2+exp (-x)+1) := by
    have z := shift_weight x hδ
    rw [← e,abs_mul,abs_of_pos l] at z
    have f : |v-u| ≤ 1/L n * (exp (-x)^2+exp (-x)+1) := by
      rw [one_div,inv_mul_eq_div,le_div_iff₀ l,mul_comm]
      exact z
    exact f.trans (mul_le_mul_of_nonneg_right o.scale (by positivity))
  change |v-exp (-x)| ≤ slowRate n*(exp (-x)^2+2*exp (-x)+1)
  exact (abs_sub_le _ u _).trans (by linarith only [eu,ev])

lemma damping_profile {t v s : ℝ} (ht : 0 ≤ t) (hv : t/2 ≤ v) (hs : 0 ≤ s)
    (hg : |v-t| ≤ s*(t^2+2*t+1)) :
    |t^2/2*exp (-v) - t^2/2*exp (-t)| ≤ 500*s := by
  have b : |t^2/2| ≤ (t^2+2*t+1)/2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t^2/2)]
    linarith
  have w := (exp_negative_diff v t).trans (mul_le_mul hg
    (exp_le_exp.mpr (neg_le_neg (le_min hv (by linarith : t/2 ≤ t))))
    (exp_pos _).le (by positivity))
  rw [← mul_sub,abs_mul]
  apply (mul_le_mul b w (abs_nonneg _) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right (power_exp_four ht) hs]

lemma RateOrder.damped_quadratic (o : RateOrder n) {x v : ℝ}
    (hv : L n*exp (-x)/2 ≤ v) :
    |L n^2*(exp (-v)*(1-A x)) - (L n*exp (-x))^2/2*exp (-v)| ≤ 24*slowRate n := by
  have l := o.pos
  have t := mul_pos l (exp_pos (-x))
  rw [show L n^2*(exp (-v)*(1-A x)) - (L n*exp (-x))^2/2*exp (-v) =
      L n^2*exp (-v)*((1-A x)-exp (-x)^2/2) by ring,abs_mul,
      abs_of_pos (by positivity : 0 < L n^2*exp (-v))]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hv))
    (sq_nonneg _)) (asym_quadratic x) (abs_nonneg _) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left o.scale (by norm_num : (0:ℝ) ≤ 24))
  rw [← mul_div_assoc 24,le_div_iff₀ l]
  linarith only [exp_damp_three t.le]

end RT
