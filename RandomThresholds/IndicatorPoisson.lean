module

public import RandomThresholds.PoissonEvents

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {E I : Type*} {s : Finset E} {S : Finset I} {p δ r : ℝ}
  {A : I → Finset E → Prop}

def indicatorCount (A : I → Finset E → Prop) (S : Finset I) (u : Finset E) :=
  (S.filter (fun i => A i u)).card

def indicatorLaw (s : Finset E) (p : ℝ) (A : I → Finset E → Prop)
    (S : Finset I) (P : ℕ → Prop) :=
  prob s p (fun u => P (indicatorCount A S u))

/-- A bound on the dependence of one indicator on any preceding partial count. -/
def CountDependence (s : Finset E) (p : ℝ) (A : I → Finset E → Prop) (δ r : ℝ) :=
  ∀ (S : Finset I) (i : I), i ∉ S → ∀ P : ℕ → Prop,
    |prob s p (fun u => A i u ∧ P (indicatorCount A S u)) - δ*indicatorLaw s p A S P| ≤ r

lemma indicator_recurrence (h : CountDependence s p A δ r) {i : I} (hi : i ∉ S)
    (P : ℕ → Prop) :
    |indicatorLaw s p A (insert i S) P - ((1-δ)*indicatorLaw s p A S P +
      δ*indicatorLaw s p A S (fun k => P (k+1)))| ≤ 2*r := by
  have e : indicatorLaw s p A (insert i S) P = indicatorLaw s p A S P +
      prob s p (fun u => A i u ∧ P (indicatorCount A S u+1)) -
      prob s p (fun u => A i u ∧ P (indicatorCount A S u)) := by
    unfold indicatorLaw prob avg
    rw [← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    by_cases a : A i u
    · simp only [indicatorCount,filter_insert,ite_true,card_insert_of_notMem
        (show i ∉ S.filter (fun j => A j u) by simp [hi]),a,true_and]
      ring
    · simp only [indicatorCount,filter_insert,a,ite_false,false_and]
      ring
  have a := abs_le.mp (h S i hi P)
  have b := abs_le.mp (h S i hi (fun k => P (k+1)))
  rw [e,abs_le]
  constructor <;> linarith only [a,b]

lemma indicator_cut (h : CountDependence s p A δ r) (hd : δ ∈ Set.Icc (0:ℝ) 1)
    (S : Finset I) (m : ℕ) (hm : S.card < m) (P : ℕ → Prop) :
    |indicatorLaw s p A S P - poissonCut m P (S.card*δ)| ≤ S.card*(2*r+2*δ^2) := by
  induction S using Finset.induction_on generalizing m P with
  | empty =>
    simp only [card_empty,Nat.cast_zero,zero_mul,poissonCut_zero hm P]
    simp [indicatorLaw,prob,indicatorCount]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at hm ⊢
    have a := ih m (by omega) P
    have b := ih (m-1) (by omega) (fun k => P (k+1))
    have g := poissonCut_step m P (mul_nonneg (Nat.cast_nonneg S.card) hd.1) hd.1
    have e := bernoulli_mixture_error hd a b (indicator_recurrence h hi P) g
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact e.trans_eq (by ring)

theorem indicator_tv (h : CountDependence s p A δ r) (hd : δ ∈ Set.Icc (0:ℝ) 1)
    (S : Finset I) (P : ℕ → Prop) :
    |indicatorLaw s p A S P - poissonEvent (S.card*δ) P| ≤ S.card*(2*r+2*δ^2) := by
  have ha := mul_nonneg (Nat.cast_nonneg S.card) hd.1
  apply le_of_tendsto ((tendsto_const_nhds (x := indicatorLaw s p A S P)).sub
    (poissonCut_limit ha P)).abs
  filter_upwards [eventually_gt_atTop S.card] with m hm
  exact indicator_cut h hd S m hm P
end RT
