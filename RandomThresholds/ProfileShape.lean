module

public import RandomThresholds.SecondRigid

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

/-- The signed coefficient in the second-order transition law. -/
def profile (δ x : ℝ) := (x+δ)*slopeF x

lemma profile_cont (δ : ℝ) : Continuous (profile δ) :=
  (continuous_id'.add continuous_const).mul slopeF_cont

lemma shift_weight (x : ℝ) {δ : ℝ} (h : δ ∈ Set.Icc (0:ℝ) 1) :
    |(x+δ)*exp (-x)| ≤ exp (-x)^2 + exp (-x) + 1 := by
  rw [abs_mul,abs_of_pos (exp_pos _)]
  have g := abs_add_le x δ
  rw [abs_of_nonneg h.1] at g
  linarith only [shift_envelope x,mul_le_mul_of_nonneg_right
    (show |x+δ| ≤ |x|+1 by linarith only [g,h.2]) (exp_pos (-x)).le]

lemma power_exp_four {t : ℝ} (h : 0 ≤ t) :
    (t^2+2*t+1)^2 * exp (-(t/2)) ≤ 1000 := by
  have a := pow_div_factorial_le_exp (t/2) (by positivity) 4
  have b := pow_div_factorial_le_exp (t/2) (by positivity) 3
  have c := pow_div_factorial_le_exp (t/2) (by positivity) 2
  norm_num [Nat.factorial] at a b c
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [a,b,c,add_one_le_exp (t/2),h,exp_pos (t/2)]

lemma profile_bound {δ : ℝ} (h : δ ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    |profile δ x| ≤ 10 := by
  have y := exp_pos (-x)
  rw [profile,slopeF,F,mul_comm (exp _) (exp (-x)),← mul_assoc,abs_mul,abs_of_pos (exp_pos _)]
  apply le_trans _ (exp_envelope y.le)
  exact mul_le_mul ((shift_weight x h).trans (by linarith))
    (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)

lemma RateOrder.t_scale (o : RateOrder n) (D : ℝ) :
    L n*exp (-(D-L n)) = exp (-(D-K n)) := by
  rw [K,show -(D-(L n+log (L n))) = log (L n)+ -(D-L n) by ring,exp_add,exp_log o.pos]

/-- A uniform derivative estimate with the exponential damping retained. -/
lemma profile_tangent {x δ u s : ℝ} (h : δ ∈ Set.Icc (0:ℝ) 1)
    (hs : 0 ≤ s) (hu : exp (-x)/2 ≤ u)
    (hv : |u-exp (-x)| ≤ s*(exp (-x)^2+2*exp (-x)+1)) :
    |(x+δ)*exp (-x)*exp (-u) - profile δ x| ≤ 1000*s := by
  have a := exp_pos (-x)
  have b : |(x+δ)*exp (-x)| ≤ exp (-x)^2+2*exp (-x)+1 :=
    (shift_weight x h).trans (by linarith)
  rw [profile,slopeF,F,mul_comm (exp (-exp (-x))) (exp (-x)),← mul_assoc (x+δ) (exp (-x)),
    ← mul_sub,abs_mul]
  have w := (exp_negative_diff u (exp (-x))).trans (mul_le_mul hv
    (exp_le_exp.mpr (neg_le_neg (le_min hu (by linarith : exp (-x)/2 ≤ exp (-x)))))
    (exp_pos _).le (by positivity))
  apply (mul_le_mul b w (abs_nonneg _) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right (power_exp_four a.le) hs]

end RT
