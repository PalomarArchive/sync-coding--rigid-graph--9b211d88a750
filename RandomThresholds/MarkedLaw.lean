module

public import RandomThresholds.CoreAutomorphisms

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {E I : Type*} {s : Finset E} {S : Finset I} {δ r : ℝ}
  {A : I → Finset E → Prop} {Y : Finset E → ℕ}

lemma avg_bound_abs (hp : p ∈ Set.Icc (0:ℝ) 1) {f : Finset E → ℝ}
    (h : ∀ u, |f u| ≤ r) : |avg s p f| ≤ r := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← avg_const s p r]
  apply sum_le_sum
  intro u _
  rw [abs_mul,abs_of_nonneg (weight_nonneg s p hp u)]
  exact mul_le_mul_of_nonneg_left (h u) (weight_nonneg s p hp u)

lemma avg_distance (hp : p ∈ Set.Icc (0:ℝ) 1) {f g : Finset E → ℝ}
    (h : ∀ u, |f u-g u| ≤ r) : |avg s p f - avg s p g| ≤ r := by
  have e := avg_bound_abs (s:=s) (f:=fun u => f u-g u) hp h
  simpa only [avg,mul_sub,sum_sub_distrib] using e

lemma avg_mixture (s : Finset E) (p δ : ℝ) (f g : Finset E → ℝ) :
    avg s p (fun u => (1-δ)*f u + δ*g u) = (1-δ)*avg s p f + δ*avg s p g := by
  unfold avg
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

def markedLaw (s : Finset E) (p : ℝ) (A : I → Finset E → Prop)
    (Y : Finset E → ℕ) (S : Finset I) (P : ℕ → ℕ → Prop) :=
  prob s p (fun u => P (indicatorCount A S u) (Y u))

def MarkedDependence (s : Finset E) (p : ℝ) (A : I → Finset E → Prop)
    (Y : Finset E → ℕ) (δ r : ℝ) :=
  ∀ (S : Finset I) (i : I), i ∉ S → ∀ P : ℕ → ℕ → Prop,
    |prob s p (fun u => A i u ∧ P (indicatorCount A S u) (Y u)) -
      δ*markedLaw s p A Y S P| ≤ r

lemma marked_recurrence (h : MarkedDependence s p A Y δ r) {i : I} (hi : i ∉ S)
    (P : ℕ → ℕ → Prop) :
    |markedLaw s p A Y (insert i S) P - ((1-δ)*markedLaw s p A Y S P +
      δ*markedLaw s p A Y S (fun k => P (k+1)))| ≤ 2*r := by
  have e : markedLaw s p A Y (insert i S) P = markedLaw s p A Y S P +
      prob s p (fun u => A i u ∧ P (indicatorCount A S u+1) (Y u)) -
      prob s p (fun u => A i u ∧ P (indicatorCount A S u) (Y u)) := by
    unfold markedLaw prob avg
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

end RT
