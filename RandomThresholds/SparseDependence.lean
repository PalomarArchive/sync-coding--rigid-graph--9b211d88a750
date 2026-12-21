module

public import RandomThresholds.FullOrderVariance

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma order_test_trivial (n : ℕ) (d : Bool) (hp : p ∈ Set.Icc (0:ℝ) 1) (P : ℕ → Prop) :
    |law d n p (fun R => P (autCount R)) - ind (P 1)| ≤ 1-law d n p Asym := by
  have a := law_unit d n hp (fun R => P (autCount R))
  by_cases e : P 1
  · have f : law d n p Asym ≤ law d n p (fun R => P (autCount R)) := by
      apply prob_mono _ _ hp
      intro _ _ t
      dsimp only
      rwa [asym_autCount t]
    rw [ind,ite_eq_left e,abs_of_nonpos (sub_nonpos.mpr a.2)]
    linarith only [f]
  rw [ind,ite_eq_right e,sub_zero,abs_of_nonneg a.1]
  unfold law
  rw [← prob_not]
  apply prob_mono _ _ hp
  intro _ _ t h
  exact e ((asym_autCount h) ▸ t)

lemma trivial_deficit (d : Bool) (n : ℕ) (p : ℝ) :
    orderDeficit d n p (· = 1) = -asymCoreCov d n p := by
  have a : (fun R : Network (Fin n) => autCount R = 1) = Asym := by
    funext R
    exact propext asym_iff_order_one.symm
  have b : (fun R : Network (Fin n) => Core R ∧ autCount R = 1) = Rigid := by
    funext R
    exact propext (by rw [← asym_iff_order_one,and_comm,rigid_iff])
  rw [orderDeficit,coreAutLaw,a,b,asymCoreCov]
  ring

theorem RateOrder.sparse_dependence (o : RateOrder n) (d : Bool)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : p ≤ 1/2) (P : ℕ → Prop) :
    |orderDeficit d n p P| ≤ asymCoreCov d n p + 80*symRate n := by
  have c := Set.Ioo_subset_Icc_self hp
  have a := o.sparse_mark d hp h P
  rw [abs_sub_comm] at a
  have e := mul_le_mul_of_nonneg_left (order_test_trivial n d c P) (law_unit d n c Core).1
  rw [← abs_of_nonneg (law_unit d n c Core).1,← abs_mul,mul_sub,
    abs_of_nonneg (law_unit d n c Core).1] at e
  apply ((abs_sub_le _ _ _).trans (add_le_add e a)).trans
  unfold asymCoreCov
  linarith only [o.rigid_sparse_gap d hp h]

end RT
