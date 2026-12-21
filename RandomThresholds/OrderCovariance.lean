module

public import RandomThresholds.SmallOrderTests

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {P : ℕ → Prop}

/-- Positive if the specified orders are less likely among cores. -/
def orderDeficit (d : Bool) (n : ℕ) (p : ℝ) (P : ℕ → Prop) :=
  law d n p Core * law d n p (fun R => P (autCount R)) - coreAutLaw d n p P

lemma early_deficit (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (g : SmallOrders n P) (h : trialMean d n (1-p) ≤ 99/100*L n) :
    |orderDeficit d n p P| ≤ 40*symRate n := by
  have c := Set.Ioo_subset_Icc_self hp
  have a := o.early_orders (flip_open hp) g h
  rw [← autCount_flip] at a
  have e := law_unit d n c Core
  have u := law_unit d n c (fun R => P (autCount R))
  obtain ⟨b,_,v,_⟩ := coreAut_bounds (n:=n) d c P
  rw [orderDeficit,abs_le]
  constructor <;> linarith only [a,v,b,mul_nonneg e.1 u.1,mul_le_of_le_one_left u.1 e.2]

lemma CostOrder.digraph_deficit {x : ℝ} (o : CostOrder n x) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : 1/2 ≤ p) (g : SmallOrders n P) :
    |orderDeficit true n p P| ≤ 40*x := by
  rcases le_total (trialMean true n (1-p)) (99/100*L n) with v|v
  · exact (early_deficit o.toRateOrder hp g v).trans (by linarith only [o.sym])
  rw [trial_D,mul_assoc] at v
  have e := (abs_le.mp ((o.dense p ⟨h,hp.2.le⟩).trans o.high_density)).1
  have c := Set.Ioo_subset_Icc_self hp
  have b := product_gap (law_unit true n c (fun R => P (autCount R))) (law_unit true n c Core)
  have a := (coreAut_bounds (n:=n) true c P).2.2.1
  rw [orderDeficit,mul_comm,abs_le]
  constructor
  · linarith only [e,o.small_dc v,o.sym,o.positive,a,b.2]
  · linarith only [b.1,o.upper_mark_gap hp h g]

end RT
