module

public import RandomThresholds.CountRecursion
public import RandomThresholds.PoissonStep

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {S : Finset (Edge n)}

lemma bernoulli_mixture_error {a b c d x y δ ε f g : ℝ} (hδ : δ ∈ Set.Icc (0:ℝ) 1)
    (ha : |a-c| ≤ ε) (hb : |b-d| ≤ ε)
    (hx : |x-((1-δ)*a+δ*b)| ≤ f) (hy : |y-((1-δ)*c+δ*d)| ≤ g) :
    |x-y| ≤ ε+f+g := by
  have r := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 hδ.1
  have t := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 hδ.1
  have u := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 (sub_nonneg.mpr hδ.2)
  have v := mul_le_mul_of_nonneg_left (abs_le.mp ha).2 (sub_nonneg.mpr hδ.2)
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith only [hx,hy,r,t,u,v]

def pairStepCost (n : ℕ) (p : ℝ) :=
  4*interaction n (1-p) 4 + 2*(pairProb n p)^2

lemma poissonCut_zero {m : ℕ} (hm : 0 < m) (P : ℕ → Prop) :
    poissonCut m P 0 = ind (P 0) := by
  rw [poissonCut,sum_eq_single_of_mem 0 (mem_range.mpr hm)]
  · simp [poissonMass]
  · intro k _ hk
    simp [poissonMass,zero_pow hk]

theorem pair_poisson_cut_scaled {η : ℝ} (budget : CouplingBudget n p η)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : S ⊆ edges false n)
    (m : ℕ) (hm : S.card < m) (P : ℕ → Prop) :
    |countLaw p S P - poissonCut m P (S.card*pairProb n p)| ≤ S.card*(4 * (η * interaction n (1-p) 4) + 2*(pairProb n p)^2) := by
  induction S using Finset.induction_on generalizing m P with
  | empty =>
    simp only [card_empty,Nat.cast_zero,zero_mul,poissonCut_zero hm P]
    simp [countLaw,prob,pairCount]
  | @insert i S hne ih =>
    rw [card_insert_of_notMem hne] at hm ⊢
    obtain ⟨hi,hS⟩ := insert_subset_iff.mp hs
    have hd : pairProb n p ∈ Set.Icc (0:ℝ) 1 := by
      rw [← pair_probability hi]
      exact prob_bounds _ _ hp _
    have a := ih hS m (by omega) P
    have b := ih hS (m-1) (by omega) (fun k => P (k+1))
    have g := poissonCut_step m P (mul_nonneg (Nat.cast_nonneg S.card) hd.1) hd.1
    have e := bernoulli_mixture_error hd a b (count_recursion_scaled budget hp hi hS hne P) g
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact e.trans_eq (by ring)

theorem pair_poisson_cut (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : S ⊆ edges false n)
    (m : ℕ) (hm : S.card < m) (P : ℕ → Prop) :
    |countLaw p S P - poissonCut m P (S.card*pairProb n p)| ≤ S.card*pairStepCost n p := by
  simpa only [one_mul,pairStepCost] using pair_poisson_cut_scaled (basic_budget n hp) hp hs m hm P

end RT
