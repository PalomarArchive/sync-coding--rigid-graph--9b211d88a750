module

public import RandomThresholds.TableRate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

/-- A second approximation to the centering of the degree transition. -/
def K₂ (n : ℕ) := L n + log (K n)

lemma RateOrder.L_le_K (o : RateOrder n) : L n ≤ K n := by
  unfold K
  linarith [o.ll]

lemma RateOrder.K_pos (o : RateOrder n) : 0 < K n := o.pos.trans_le o.L_le_K

lemma RateOrder.K_le_K₂ (o : RateOrder n) : K n ≤ K₂ n := by
  exact add_le_add le_rfl (log_le_log o.pos o.L_le_K)

lemma RateOrder.log_sq (o : RateOrder n) : log (L n)^2 ≤ L n := by
  have h := o.ll
  have e := pow_div_factorial_le_exp (log (L n)) (by linarith) 3
  rw [exp_log o.pos] at e
  norm_num [Nat.factorial] at e
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (log (L n))),e,o.pos]

lemma RateOrder.slow_sq (o : RateOrder n) : slowRate n^2 ≤ 1/L n := by
  rw [slowRate,div_pow,div_le_div_iff₀ (pow_pos o.pos _) o.pos]
  linarith only [mul_le_mul_of_nonneg_right o.log_sq o.pos.le]

lemma RateOrder.K₂_le (o : RateOrder n) : K₂ n ≤ 2*L n := by
  have l := o.pos
  have e := log_le_log o.K_pos o.loggap
  rw [log_mul (by norm_num) l.ne'] at e
  have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  unfold K₂
  nlinarith [o.log_sq,o.ll]

lemma RateOrder.F₂_eq (o : RateOrder n) (D : ℝ) :
    F (D-K₂ n) = exp (-(K n*exp (-(D-L n)))) := by
  rw [F,K₂,show -(D-(L n + log (K n))) = log (K n) + -(D-L n) by ring,
    exp_add, exp_log o.K_pos]

lemma RateOrder.intensity (o : RateOrder n) (D : ℝ) :
    exp (-(D-K₂ n)) = (1+slowRate n)*exp (-(D-K n)) := by
  have a : ∀ x : ℝ, 0 < x → exp (-(D-(L n+log x))) = x*exp (-(D-L n)) := by
    intro x hx
    rw [show -(D-(L n+log x)) = log x + -(D-L n) by ring,exp_add,exp_log hx]
  rw [K₂,a _ o.K_pos,K,a _ o.pos,slowRate]
  have h := o.pos
  field_simp

lemma RateOrder.F₂_small (o : RateOrder n) {D : ℝ} (h : D ≤ L n) :
    F (D-K₂ n) ≤ 1/L n :=
  (curveF.mono (sub_le_sub_left o.K_le_K₂ D)).trans (o.F_small h)

lemma RateOrder.F₂_tail (o : RateOrder n) {D : ℝ} (h : 3*L n ≤ D) :
    1-F (D-K₂ n) ≤ 1/(n:ℝ) := by
  have b : exp (-(D-K₂ n)) ≤ 1/(n:ℝ) := by
    rw [← exp_log_inv (by have := o.size;omega)]
    exact exp_le_exp.mpr (by linarith [o.K₂_le])
  rw [F]
  linarith only [b,add_one_le_exp (-exp (-(D-K₂ n)))]

lemma A_above_square (x : ℝ) : 1-A x ≤ exp (-x)^2 := by
  have g := mul_le_mul_of_nonneg_left (add_one_le_exp (-exp (-x)))
    (show 0 ≤ 1+exp (-x) by positivity)
  unfold A F
  linarith only [g]

lemma exp_envelope {t : ℝ} (ht : 0 ≤ t) :
    (t^2+3*t+1)*exp (-(9/10*t)) ≤ 10 := by
  have e := pow_div_factorial_le_exp (9/10*t) (by positivity) 2
  norm_num [Nat.factorial] at e
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [add_one_le_exp (9/10*t),ht,e,sq_nonneg t]

end RT
