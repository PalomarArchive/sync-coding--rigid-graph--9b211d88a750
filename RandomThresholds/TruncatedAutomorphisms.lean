module

public import RandomThresholds.OrderCutoff

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

def factorialLaw (d : Bool) (n : ℕ) (p : ℝ) (P : ℕ → Prop) :=
  poissonEvent (isoTarget d n p) (fun k => P k.factorial)

variable {P : ℕ → Prop}

lemma factorial_unit (d : Bool) (n : ℕ) (p : ℝ) (P : ℕ → Prop) :
    factorialLaw d n p P ∈ Set.Icc (0:ℝ) 1 :=
  poissonEvent_unit (isoTarget_pos d n p).le _

lemma RateOrder.early_orders (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (g : SmallOrders n P) (hd : trialMean d n p ≤ 99/100*L n) :
    law d n p (fun R => P (autCount R)) ≤ 40*symRate n := by
  have b := trial_lower d n hp.1.le
  exact RateRange.small_orders ⟨o.size,o.large,hp,by linarith [o.pos]⟩ g hd

theorem RateOrder.order_test (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (g : SmallOrders n P) (h : p ≤ 1/2) :
    |law d n p (fun R => P (autCount R)) - factorialLaw d n p P| ≤ 40*symRate n := by
  rcases le_total (trialMean d n p) (99/100*L n) with a|a
  · have v : factorialLaw d n p P ≤ 4*symRate n := g.poisson a
    have c := law_unit d n (Set.Ioo_subset_Icc_self hp) (fun R => P (autCount R))
    rw [abs_le]
    constructor
    · linarith only [v,c.1,symRate_pos n]
    · linarith only [o.early_orders hp g a,(factorial_unit d n p P).1]
  exact (o.autCount_direct hp h a P).trans (by linarith only [symRate_pos n])

theorem RateOrder.order_test_min (o : RateOrder n) (d : Bool) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (g : SmallOrders n P) :
    |law d n p (fun R => P (autCount R)) - factorialLaw d n (min p (1-p)) P| ≤
      40*symRate n := by
  rcases le_total p (1-p) with h|h
  · rw [min_eq_left h]
    exact o.order_test hp g (by linarith)
  · rw [min_eq_right h,autCount_flip]
    exact o.order_test (flip_open hp) g (by linarith)

lemma RateOrder.factorial_far (o : RateOrder n) (h : 1/2 ≤ p) (d : Bool) (P : ℕ → Prop) :
    |factorialLaw d n p P - ind (P 1)| ≤ 1/(n:ℝ) := by
  have a := isoTarget_pos d n p
  have b := poissonEvent_lip a.le (le_refl (0:ℝ)) (fun k => P k.factorial)
  rw [poisson_zero_parameter,sub_zero,abs_of_pos a] at b
  apply b.trans
  rw [← exp_log_inv (by have := o.size;omega),isoTarget,exp_le_exp]
  linarith only [o.half_order h,trial_lower d n (show 0 ≤ p by linarith),o.pos]

end RT
