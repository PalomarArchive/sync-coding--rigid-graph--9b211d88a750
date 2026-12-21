module

public import RandomThresholds.SubcriticalRate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

/-- The zero branch avoids counting the empty complement a second time. -/
def transition (n : ℕ) (D δ : ℝ) :=
  if D < 99/100*L n then 0 else proxy n D δ

lemma RateOrder.transition_unit (o : RateOrder n) (D : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    transition n D δ ∈ Set.Icc (0:ℝ) 1 := by
  rw [transition]
  split
  · norm_num
  · rename_i h
    have a : 0 < D := by linarith only [h,o.pos]
    exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩

lemma profile_left {δ : ℝ} (hδ : δ ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    exp (-x) * |profile δ x| ≤ 10 := by
  have a := exp_pos (-x)
  rw [profile,slopeF,F,mul_comm (exp _) (exp (-x)),← mul_assoc,abs_mul,abs_of_pos (exp_pos _)]
  set t := exp (-x)
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (shift_weight x hδ) (exp_pos (-t)).le) a.le).trans
  have g := pow_div_factorial_le_exp t a.le 3
  have b := pow_div_factorial_le_exp t a.le 2
  norm_num [Nat.factorial] at g b
  change t*((t^2+t+1)*exp (-t)) ≤ 10
  rw [exp_neg t,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [g,b,add_one_le_exp t,exp_pos t]

lemma RateOrder.early_intensity (_o : RateOrder n) {D : ℝ} (h : D ≤ 99/100*L n) :
    1 ≤ exp (-(D-L n))*symRate n := by
  rw [symRate,← exp_add,one_le_exp_iff]
  linarith

lemma RateOrder.transition_profile (o : RateOrder n) (D : ℝ) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0:ℝ) 1) :
    |L n*(F (D-K₂ n)-transition n D δ) - profile δ (D-K n)| ≤ 1000*slowRate n := by
  rw [transition]
  split
  · rename_i h
    have e := o.early_intensity h.le
    have f : L n*F (D-K₂ n) ≤ symRate n := by
      have l := exp_pos (-(D-L n))
      rw [o.F₂_eq]
      apply (mul_le_mul_of_nonneg_left (exp_neg_bound (mul_pos o.K_pos l)) o.pos.le).trans
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (mul_pos o.K_pos l)]
      linarith only [o.L_le_K,mul_le_mul_of_nonneg_left e o.K_pos.le]
    have g : 1 ≤ exp (-(D-K n))*symRate n := by
      rw [← o.t_scale]
      linarith only [mul_le_mul_of_nonneg_left e o.pos.le,o.large]
    have b : |profile δ (D-K n)| ≤ 10*symRate n := by
      linarith only [mul_le_mul_of_nonneg_right g (abs_nonneg (profile δ (D-K n))),
        mul_le_mul_of_nonneg_right (profile_left hδ (D-K n)) (symRate_pos n).le]
    rw [abs_le] at b ⊢
    constructor <;> linarith only [f,b.1,b.2,o.sym_le,o.slow_pos,
      mul_nonneg o.pos.le (F_unit (D-K₂ n)).1]
  · rename_i h
    exact o.proxy_profile hδ (by linarith [o.pos])

lemma RateOrder.late_transition (o : RateOrder n) {D δ : ℝ} (h : 6*L n ≤ D)
    (hδ : δ ≤ 1) : 1-transition n D δ ≤ 1/(n:ℝ) := by
  have a : 0 ≤ D/2 := by linarith only [o.pos,h]
  have e := pow_div_factorial_le_exp (D/2) a 2
  norm_num [Nat.factorial] at e
  have b : D+δ ≤ exp (D/2) := by nlinarith [o.large]
  have c : exp (D/2)*exp (-(D-L n)) ≤ 1/(n:ℝ) := by
    rw [← exp_add,← exp_log_inv (by have := o.order2; omega),exp_le_exp]
    linarith only [h,o.pos]
  rw [transition,ite_eq_right (by linarith [o.pos]),proxy]
  linarith only [c,mul_le_mul_of_nonneg_right b (exp_pos (-(D-L n))).le,
    add_one_le_exp (-((D+δ)*exp (-(D-L n))))]

end RT
