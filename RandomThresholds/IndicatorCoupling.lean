module

public import RandomThresholds.IndicatorPoisson

@[expose] public section
noncomputable section
namespace RT
open Real Finset
open scoped Classical

variable {E I : Type*} [DecidableEq E] [Fintype I] {s : Finset E} {p δ α β : ℝ}
  {A B : I → Finset E → Prop}

omit [DecidableEq E] in
lemma indicator_change_bound (hp : p ∈ Set.Icc (0:ℝ) 1)
    (S : Finset I) (X : Finset E → Prop)
    (ha : 0 ≤ α) (h : ∀ j ∈ S, prob s p (fun u => X u ∧ ¬(A j u ↔ B j u)) ≤ α) :
    prob s p (fun u => X u ∧ indicatorCount A S u ≠ indicatorCount B S u) ≤
      Fintype.card I * α := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ S)) ha)
  apply cover_bound _ hp S _ (fun j u => X u ∧ ¬(A j u ↔ B j u)) α _ h
  intro u _ e
  by_contra! g
  apply e.2
  unfold indicatorCount
  congr 1
  exact filter_congr fun j hj => g j hj e.1

omit [Fintype I] in
lemma indicator_independent {X : Finset E → Prop} {M : Finset E}
    (hm : M ⊆ s) (hx : Reads M X) (hb : ∀ j, Reads (s \ M) (B j))
    (S : Finset I) (P : ℕ → Prop) :
    prob s p (fun u => X u ∧ P (indicatorCount B S u)) =
      prob s p X * indicatorLaw s p B S P := by
  apply prob_indep p hm sdiff_subset _ hx
  · intro u v e
    have a : indicatorCount B S u = indicatorCount B S v := by
      unfold indicatorCount
      congr 1
      exact filter_congr fun j _ => hb j u v e
    exact iff_of_eq (congrArg P a)
  · exact disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 h

theorem dependence_by_coupling (hp : p ∈ Set.Icc (0:ℝ) 1)
    (M : I → Finset E) (C : I → I → Finset E → Prop)
    (hm : ∀ i, M i ⊆ s) (ha : ∀ i, Reads (M i) (A i))
    (hb : ∀ i j, Reads (s \ M i) (C i j))
    (he : ∀ i, prob s p (A i) = δ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (u : ∀ i j, i ≠ j → prob s p (fun t => ¬(A j t ↔ C i j t)) ≤ α)
    (v : ∀ i j, i ≠ j → prob s p (fun t => A i t ∧ ¬(A j t ↔ C i j t)) ≤ β) :
    CountDependence s p A δ (Fintype.card I * (β + δ*α)) := by
  intro S i hi P
  have q (j) (hj : j ∈ S) : i ≠ j := (ne_of_mem_of_not_mem hj hi).symm
  have g := indicator_change_bound (s := s) (A := A) (B := C i) hp S (fun _ => True)
    hα (fun j hj => by simp only [true_and]; exact u i j (q j hj))
  simp only [true_and] at g
  have w := indicator_change_bound (s := s) (A := A) (B := C i) hp S (A i)
    hβ (fun j hj => v i j (q j hj))
  have l := event_difference (s := s) hp (fun t => P (indicatorCount (C i) S t))
    (fun t => P (indicatorCount A S t))
    (fun t => indicatorCount A S t ≠ indicatorCount (C i) S t)
    (fun _ h => iff_of_eq (congrArg P (not_not.mp h).symm))
  have r := event_difference (s := s) hp
    (fun t => A i t ∧ P (indicatorCount A S t))
    (fun t => A i t ∧ P (indicatorCount (C i) S t))
    (fun t => A i t ∧ indicatorCount A S t ≠ indicatorCount (C i) S t) (by
      intro t h
      by_cases e : A i t
      · rw [show indicatorCount A S t = indicatorCount (C i) S t by
          exact by_contra fun f => h ⟨e,f⟩]
      · simp [e])
  rw [indicator_independent (hm i) (ha i) (hb i),he] at r
  have d : 0 ≤ δ := (prob_bounds _ _ hp _).1.trans_eq (he i)
  have z := mul_le_mul_of_nonneg_left (l.trans g) d
  rw [← abs_of_nonneg d,← abs_mul,mul_sub,abs_of_nonneg d] at z
  have y := abs_le.mp (r.trans w)
  rw [abs_le] at z ⊢
  unfold indicatorLaw at y ⊢
  constructor <;> linarith only [y,z]
end RT
