module

public import RandomThresholds.OrderEvent

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {x : ℝ} {P : ℕ → Prop}

lemma CostOrder.upper_mark_gap (o : CostOrder n x) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : 1/2 ≤ p) (g : SmallOrders n P) :
    law true n p (fun R => P (autCount R)) - coreAutLaw true n p P ≤ 40*x := by
  obtain ⟨a,_,_,b⟩ := coreAut_bounds (n:=n) true (Set.Ioo_subset_Icc_self hp) P
  rcases le_total (trialMean true n (1-p)) (99/100*L n) with v|v
  · have e := o.early_orders (flip_open hp) g v
    rw [← autCount_flip] at e
    linarith only [e,o.sym,a]
  rw [trial_D,mul_assoc] at v
  have e := (abs_le.mp ((o.dense p ⟨h,hp.2.le⟩).trans o.high_density)).1
  linarith only [e,b,o.small_dc v,o.sym,o.positive]

theorem CostOrder.directed_mark (o : CostOrder n x) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (g : SmallOrders n P) :
    |coreAutLaw true n p P - transition n (2*n*p) 1 * factorialLaw true n (1-p) P| ≤
      83*x := by
  have b := o.transition_unit (2*n*p) zero_le_one
  rcases le_total p (1/2) with h|h
  · have e := o.sparse_mark true hp h P
    have v := o.factorial_far (show 1/2 ≤ 1-p by linarith) true P
    rw [abs_sub_comm] at v
    have a := mark_mul_error (ind_unit (P 1)) b (o.sparse_transfer hp h) v
    apply ((abs_sub_le _ _ _).trans (add_le_add e a)).trans
    linarith only [o.sym,o.inverse]
  · have a := o.order_test (d:=true) (flip_open hp) g (by linarith)
    rw [← autCount_flip,abs_le] at a
    have u := product_gap (factorial_unit true n (1-p) P) b
    have f := o.late_transition (D:=2*n*p) (δ:=1) (by linarith only [o.half_order h]) le_rfl
    have v := (coreAut_bounds (n:=n) true (Set.Ioo_subset_Icc_self hp) P).2.2.1
    rw [mul_comm (transition _ _ _),abs_le]
    constructor
    · linarith only [a.1,u.1,o.upper_mark_gap hp h g,o.sym,o.positive]
    · linarith only [a.2,u.2,f,v,o.inverse,o.sym,o.positive]

end RT
