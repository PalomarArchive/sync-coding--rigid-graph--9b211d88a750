module

public import RandomThresholds.TruncatedAutomorphisms

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma coreAut_bounds (d : Bool) (hp : p ∈ Set.Icc (0:ℝ) 1) (P : ℕ → Prop) :
    0 ≤ coreAutLaw d n p P ∧ coreAutLaw d n p P ≤ law d n p Core ∧
    coreAutLaw d n p P ≤ law d n p (fun R => P (autCount R)) ∧
    law d n p (fun R => P (autCount R)) - coreAutLaw d n p P ≤ 1-law d n p Core := by
  refine ⟨(law_unit d n hp _).1,prob_mono _ _ hp (fun _ _ h => h.1),
    prob_mono _ _ hp (fun _ _ h => h.2),?_⟩
  unfold law coreAutLaw
  apply (prob_cost _ hp _ _).trans
  rw [← prob_not]
  exact prob_mono _ _ hp fun _ _ h t => h.2 ⟨t,h.1⟩

lemma RateOrder.sparse_mark (o : RateOrder n) (d : Bool) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) (P : ℕ → Prop) :
    |coreAutLaw d n p P - law d n p Core * ind (P 1)| ≤ 40*symRate n := by
  have c := Set.Ioo_subset_Icc_self hp
  obtain ⟨a,b,_⟩ := coreAut_bounds (n:=n) d c P
  have e := o.rigid_sparse_gap d hp h
  by_cases t : P 1
  · have g : law d n p Rigid ≤ coreAutLaw d n p P := by
      apply prob_mono _ _ c
      intro u _ f
      obtain ⟨v,w⟩ := rigid_iff.mp f
      exact ⟨w,by rwa [asym_autCount v]⟩
    rw [ind,ite_eq_left t,mul_one,abs_le]
    constructor <;> linarith only [b,e,g,symRate_pos n]
  · have g : coreAutLaw d n p P ≤ law d n p ResidualSym := by
      apply prob_mono _ _ c
      intro u _ f
      exact ⟨fun i _ hi _ => (core_no_iso o.order2 net_loop f.1 i hi).elim,
        fun v => t ((asym_autCount v) ▸ f.2)⟩
    rw [ind,ite_eq_right t,mul_zero,sub_zero,abs_of_nonneg a]
    exact g.trans (o.residual_uniform d hp h)

lemma mark_mul_error {a b c e u v : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (h : |a-b| ≤ u) (g : |c-e| ≤ v) :
    |a*c-b*e| ≤ u+v := by
  apply (abs_sub_le _ (b*c) _).trans
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hc.1,abs_of_nonneg hb.1]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hc.2).trans h)
    ((mul_le_of_le_one_left (abs_nonneg _) hb.2).trans g)

end RT
