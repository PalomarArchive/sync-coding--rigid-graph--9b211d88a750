module

public import RandomThresholds.DenseOrderCov

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {P : ℕ → Prop}

lemma PowerOrder.lower_deficit (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) (g : SmallOrders n P) (e : ¬P 1) (d : Bool) :
    |orderDeficit d n p P - transition n (trialMean d n p) 1 * factorialLaw d n p P| ≤
      122*powerCost n := by
  have c := Set.Ioo_subset_Icc_self hp
  have a := o.sparse_mark d hp h P
  rw [ind,ite_eq_right e,mul_zero,sub_zero] at a
  have b : |law d n p Core - transition n (trialMean d n p) 1| ≤ 42*powerCost n := by
    cases d
    · rw [trial_G]
      exact (o.direct_core hp (by linarith)).trans (by linarith only [power_pos n])
    · rw [trial_D]
      exact o.sparse_transfer hp h
  have w := mark_mul_error (law_unit d n c (fun R => P (autCount R)))
    (o.transition_unit _ zero_le_one) b (o.order_test (d:=d) hp g h)
  rw [orderDeficit,sub_right_comm]
  exact ((abs_sub _ _).trans (add_le_add w a)).trans (by linarith only [power_sym n])

theorem LargeSize.deficit_approx (h : LargeSize n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (g : SmallOrders n P) (e : ¬P 1) (d : Bool) :
    |orderDeficit d n p P - transition n (trialMean d n p) 1 * factorialLaw d n p P| ≤
      311*powerCost n := by
  rcases le_total p (1/2) with a|a
  · exact (h.tests.lower_deficit hp a g e d).trans (by linarith only [power_pos n])
  have u := h.upper_deficit hp a g d
  have v := h.rate.factorial_far a d P
  rw [ind,ite_eq_right e,sub_zero] at v
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (h.rate.transition_unit (trialMean d n p) zero_le_one).1]
  have b := mul_le_of_le_one_left (abs_nonneg (factorialLaw d n p P))
    (h.rate.transition_unit (trialMean d n p) zero_le_one).2
  linarith only [u,v,b,h.rate.power_inv]

end RT
