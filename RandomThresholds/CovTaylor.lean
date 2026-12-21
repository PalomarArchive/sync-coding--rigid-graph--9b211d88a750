module

public import RandomThresholds.CovDense

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

open Set

lemma poisson_two_upper {u : ℝ} (hu : 0 ≤ u) :
    1-(1+u)*exp (-u) ≤ u^2/2 := by
  let f := fun x : ℝ => x^2/2 + (1+x)*exp (-x)
  have h : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by unfold f; fun_prop)
    rw [interior_Ici]
    intro x hx
    have a := hasDerivAt_id' x
    have b := ((a.fun_pow 2).div_const 2).add ((a.const_add 1).mul a.neg.exp)
    have e : deriv f x = x*(1-exp (-x)) := by
      apply b.deriv.trans
      norm_num
      ring
    rw [e]
    exact mul_pos (mem_Ioi.mp hx) (sub_pos.mpr
      (exp_lt_one_iff.mpr (neg_neg_of_pos (mem_Ioi.mp hx))))
  have g := h.monotoneOn (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr hu) hu
  norm_num [f] at g
  linarith only [g]

lemma poisson_two_lower {u : ℝ} (hu : 0 ≤ u) :
    u^2/2*exp (-u) ≤ 1-(1+u)*exp (-u) := by
  let f := fun x : ℝ => exp x-(1+x)-x^2/2
  have h : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by unfold f; fun_prop)
    rw [interior_Ici]
    intro x hx
    have a := hasDerivAt_id' x
    have b := (a.exp.sub (a.const_add 1)).sub ((a.fun_pow 2).div_const 2)
    have e : deriv f x = exp x - (x+1) := by
      apply b.deriv.trans
      norm_num
      ring
    rw [e]
    exact sub_pos.mpr (add_one_lt_exp (mem_Ioi.mp hx).ne')
  have g := h.monotoneOn (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr hu) hu
  norm_num [f] at g
  have e := mul_le_mul_of_nonneg_right g (exp_pos (-u)).le
  linarith only [e,show exp u * exp (-u) = 1 by rw [← exp_add,add_neg_cancel,exp_zero]]

theorem asym_quadratic (x : ℝ) :
    |(1-A x)-exp (-x)^2/2| ≤ exp (-x)^3/2 := by
  have a := exp_pos (-x)
  rw [A,F,abs_of_nonpos (sub_nonpos.mpr (poisson_two_upper a.le))]
  linarith only [poisson_two_lower a.le,
    mul_le_mul_of_nonneg_left (add_one_le_exp (-exp (-x))) (sq_nonneg (exp (-x)))]

lemma exp_damp_three {t : ℝ} (ht : 0 ≤ t) : t^3 * exp (-(t/2)) ≤ 48 := by
  have g := pow_div_factorial_le_exp (t/2) (by positivity) 3
  norm_num [Nat.factorial] at g
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [g]

end RT
