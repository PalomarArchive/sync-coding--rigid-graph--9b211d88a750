module

public import RandomThresholds.CoupledCount

@[expose] public section
noncomputable section
namespace RT
open Real Finset
open scoped Classical

variable {n : ℕ} {p : ℝ} {i : Edge n} {S : Finset (Edge n)}

lemma event_difference {E : Type*} {s : Finset E} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (P Q D : Finset E → Prop) (h : ∀ u, ¬D u → (P u ↔ Q u)) :
    |prob s p P - prob s p Q| ≤ prob s p D := by
  have a : prob s p P ≤ prob s p Q + prob s p D := by
    apply le_trans _ (prob_or_le _ hp _ _)
    exact prob_mono _ _ hp fun u _ g => or_iff_not_imp_right.mpr fun e => (h u e).mp g
  have b : prob s p Q ≤ prob s p P + prob s p D := by
    apply le_trans _ (prob_or_le _ hp _ _)
    exact prob_mono _ _ hp fun u _ g => or_iff_not_imp_right.mpr fun e => (h u e).mpr g
  rw [abs_le]
  constructor <;> linarith

theorem count_dependency_scaled {η : ℝ} (budget : CouplingBudget n p η) (hp : p ∈ Set.Icc (0:ℝ) 1) (hi : i ∈ edges false n)
    (hs : S ⊆ edges false n) (hne : i ∉ S) (P : ℕ → Prop) :
    |prob (edges true n) p (fun u => pairHit i u ∧ P (pairCount S u)) -
      pairProb n p * prob (edges true n) p (fun u => P (pairCount S u))| ≤
        2 * (η * interaction n (1-p) 4) := by
  have a := (count_cost hp hi hs hne).1
  have b := count_joint_scaled budget hp hi hs hne
  have v := event_difference (s := edges true n) hp (fun u => P (outsideCount i S u))
    (fun u => P (pairCount S u)) (fun u => pairCount S u ≠ outsideCount i S u)
    (fun _ h => iff_of_eq (congrArg P (not_not.mp h).symm))
  have w := event_difference (s := edges true n) hp
    (fun u => pairHit i u ∧ P (pairCount S u)) (fun u => pairHit i u ∧ P (outsideCount i S u))
    (fun u => pairHit i u ∧ pairCount S u ≠ outsideCount i S u) (by
      intro u h
      by_cases e : pairHit i u
      · rw [show pairCount S u = outsideCount i S u by exact by_contra fun g => h ⟨e,g⟩]
      · simp [e])
  have e : prob (edges true n) p (pairHit i) = pairProb n p := pair_probability hi _
  rw [outside_independent,e] at w
  have l := (pair_bounds hp hi).1
  have r := budget.marginal i hi
  have h := mul_le_mul r (v.trans a) (abs_nonneg _) (mul_nonneg budget.positive (sq_nonneg _))
  rw [← abs_of_nonneg l,← abs_mul,mul_sub] at h
  have g : η*(1-p)^2 * interaction n (1-p) 2 = η * interaction n (1-p) 4 := by
    unfold interaction
    ring
  rw [g] at h
  rw [abs_le] at h ⊢
  have z := abs_le.mp (w.trans b)
  constructor <;> linarith only [z,h]

theorem count_dependency (hp : p ∈ Set.Icc (0:ℝ) 1) (hi : i ∈ edges false n)
    (hs : S ⊆ edges false n) (hne : i ∉ S) (P : ℕ → Prop) :
    |prob (edges true n) p (fun u => pairHit i u ∧ P (pairCount S u)) -
      pairProb n p * prob (edges true n) p (fun u => P (pairCount S u))| ≤
        2 * interaction n (1-p) 4 := by
  simpa only [one_mul] using count_dependency_scaled (basic_budget n hp) hp hi hs hne P

def countLaw (p : ℝ) (S : Finset (Edge n)) (P : ℕ → Prop) :=
  prob (edges true n) p (fun u => P (pairCount S u))

lemma count_insert (p : ℝ) (hne : i ∉ S) (P : ℕ → Prop) :
    countLaw p (insert i S) P = countLaw p S P +
      prob (edges true n) p (fun u => pairHit i u ∧ P (pairCount S u+1)) -
      prob (edges true n) p (fun u => pairHit i u ∧ P (pairCount S u)) := by
  unfold countLaw prob avg
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  by_cases e : pairHit i u
  · simp only [pairCount,filter_insert,ite_true,card_insert_of_notMem
      (show i ∉ S.filter (fun j => pairHit j u) by simp [hne]),e,true_and]
    ring
  · simp [pairCount,filter_insert,e,ind,mul_ite]
    split <;> simp_all

theorem count_recursion_scaled {η : ℝ} (budget : CouplingBudget n p η) (hp : p ∈ Set.Icc (0:ℝ) 1) (hi : i ∈ edges false n)
    (hs : S ⊆ edges false n) (hne : i ∉ S) (P : ℕ → Prop) :
    |countLaw p (insert i S) P -
      ((1-pairProb n p)*countLaw p S P + pairProb n p*countLaw p S (fun k => P (k+1)))| ≤
        4 * (η * interaction n (1-p) 4) := by
  have a := abs_le.mp (count_dependency_scaled budget hp hi hs hne P)
  have b := abs_le.mp (count_dependency_scaled budget hp hi hs hne (fun k => P (k+1)))
  rw [count_insert p hne,abs_le]
  dsimp only [countLaw] at *
  constructor <;> linarith only [a,b]

theorem count_recursion (hp : p ∈ Set.Icc (0:ℝ) 1) (hi : i ∈ edges false n)
    (hs : S ⊆ edges false n) (hne : i ∉ S) (P : ℕ → Prop) :
    |countLaw p (insert i S) P -
      ((1-pairProb n p)*countLaw p S P + pairProb n p*countLaw p S (fun k => P (k+1)))| ≤
        4 * interaction n (1-p) 4 := by
  simpa only [one_mul] using count_recursion_scaled (basic_budget n hp) hp hi hs hne P

end RT
