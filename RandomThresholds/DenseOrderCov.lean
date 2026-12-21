module

public import RandomThresholds.OrderCovariance

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {P : ℕ → Prop}

lemma PowerOrder.graph_deficit (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : 1/2 ≤ p) (g : SmallOrders n P) :
    |orderDeficit false n p P| ≤ 310*powerCost n := by
  rcases le_total (trialMean false n (1-p)) (99/100*L n) with v|v
  · exact (early_deficit o.toRateOrder hp g v).trans (by linarith only [power_sym n,power_pos n])
  have c := Set.Ioo_subset_Icc_self hp
  have a := o.coreAut hp P
  have b := o.graph_transition hp
  have w := o.autCount_direct (d:=false) (flip_open hp) (by linarith) v P
  rw [← autCount_flip] at w
  rw [trial_G] at v
  have e := o.empty_tiny (Set.Ioo_subset_Icc_self (flip_open hp)) v
  rw [sub_sub_cancel] at e
  let u := transition n (n*min p (1-p)) (graphShift p)
  let y := factorialLaw false n (1-p) P
  have t := pow_nonneg hp.1.le (n.choose 2)
  have l : |law false n p Core-u| ≤ 89*powerCost n := by
    change |law false n p Core-(u+p^(n.choose 2))| ≤ _ at b
    rw [abs_le] at b ⊢
    constructor <;> linarith only [b.1,b.2,e,t,o.power_inv,power_pos n]
  have j : u ∈ Set.Icc (0:ℝ) 1 :=
    o.transition_unit _ (by unfold graphShift;split <;> norm_num)
  have f := mark_mul_error (law_unit false n c (fun R => P (autCount R))) j l w
  change |coreAutLaw false n p P-(u*y+p^(n.choose 2)*ind (P n.factorial))| ≤ _ at a
  have m := ind_unit (P n.factorial)
  change |law false n p Core * law false n p (fun R => P (autCount R)) - u*y| ≤ _ at f
  rw [abs_le] at f a
  rw [orderDeficit,abs_le]
  constructor <;> linarith only [a.1,a.2,f.1,f.2,e,mul_nonneg t m.1,
    mul_le_of_le_one_right t m.2,power_sym n,o.power_inv,power_pos n]

theorem LargeSize.upper_deficit (h : LargeSize n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (a : 1/2 ≤ p) (g : SmallOrders n P) (d : Bool) :
    |orderDeficit d n p P| ≤ 310*powerCost n := by
  cases d
  · exact h.tests.graph_deficit hp a g
  · exact (h.endpoint.digraph_deficit hp a g).trans (by linarith only [power_sym n,power_pos n])

end RT
