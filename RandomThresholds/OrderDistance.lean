module

public import RandomThresholds.SparseDependence

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

/-- Largest absolute covariance with an event determined by group order. -/
def orderDistance (d : Bool) (n : ℕ) (p : ℝ) :=
  ⨆ P : ℕ → Prop, |orderDeficit d n p P|

lemma orderDeficit_quarter (d : Bool) (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) (P : ℕ → Prop) :
    |orderDeficit d n p P| ≤ 1/4 := by
  let a := law d n p Core
  let b := law d n p (fun R => P (autCount R))
  let c := coreAutLaw d n p P
  obtain ⟨u,v,w,e⟩ := coreAut_bounds (n:=n) d hp P
  have j : 0 ≤ a := (law_unit _ _ hp _).1
  have l : 0 ≤ b := (law_unit _ _ hp _).1
  have t : c ≤ 1 := v.trans (law_unit _ _ hp _).2
  have f : c*c ≤ a*b := mul_le_mul v w u j
  have g : a+b ≤ 1+c := by unfold a b c; linarith only [e]
  have z := pow_le_pow_left₀ (add_nonneg j l) g 2
  change |a*b-c| ≤ _
  rw [abs_le]
  constructor
  · linarith only [f,sq_nonneg (c-1/2)]
  · linarith only [z,sq_nonneg (a-b),mul_le_of_le_one_right (show 0 ≤ c from u) t,u]

lemma orderDistance_le (d : Bool) (n : ℕ) (p : ℝ) {x : ℝ}
    (h : ∀ P, |orderDeficit d n p P| ≤ x) : orderDistance d n p ≤ x := ciSup_le h

lemma orderDistance_quarter (d : Bool) (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    orderDistance d n p ≤ 1/4 := orderDistance_le d n p (orderDeficit_quarter d n hp)

lemma orderDistance_ge (d : Bool) (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) (P : ℕ → Prop) :
    |orderDeficit d n p P| ≤ orderDistance d n p := by
  refine le_ciSup (f:=fun Q => |orderDeficit d n p Q|) ?_ P
  exact ⟨1/4,by rintro _ ⟨Q,rfl⟩;exact orderDeficit_quarter d n hp Q⟩

theorem RateOrder.sparse_order_distance (o : RateOrder n) (d : Bool)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : p ≤ 1/2) :
    |orderDistance d n p - asymCoreCov d n p| ≤ 80*symRate n := by
  have g := orderDistance_le _ _ _ (o.sparse_dependence d hp h)
  have e := orderDistance_ge d n (Set.Ioo_subset_Icc_self hp) (· = 1)
  rw [trivial_deficit,abs_neg] at e
  rw [abs_le]
  constructor <;> linarith only [g,e,le_abs_self (asymCoreCov d n p),symRate_pos n]

end RT
