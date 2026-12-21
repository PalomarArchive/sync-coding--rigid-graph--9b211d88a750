module

public import RandomThresholds.Law

@[expose] public section
noncomputable section
namespace RT
open Finset Real
open scoped Classical

variable {E : Type*} [DecidableEq E] {s M N : Finset E} {A B : Finset E → Prop}

/-- An event that is determined by the keys in M. -/
def Reads (M : Finset E) (A : Finset E → Prop) :=
  ∀ u v, (∀ i ∈ M, i ∈ u ↔ i ∈ v) → (A u ↔ A v)

lemma avg_split (p : ℝ) (hM : M ⊆ s) (f : Finset E → ℝ) :
    avg s p f = avg M p (fun u => avg (s \ M) p (fun v => f (u ∪ v))) := by
  have dis {u v : Finset E} (hu : u ⊆ M) (hv : v ⊆ s \ M) : Disjoint u v :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp (hv k)).2 (hu h)
  unfold avg
  simp_rw [mul_sum]
  rw [← sum_product']
  refine sum_bij' (fun t _ => (t ∩ M,t \ M)) (fun t _ => t.1 ∪ t.2) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp ht) (Subset.refl _))⟩
  · rintro ⟨u,v⟩ ht
    obtain ⟨hu,hv⟩ := mem_product.mp ht
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp hu).trans hM)
      ((mem_powerset.mp hv).trans sdiff_subset))
  · intro t _
    ext; simp
  · rintro ⟨u,v⟩ ht
    simp only [mem_product,mem_powerset] at ht
    apply Prod.ext
    all_goals ext; simp; grind
  · intro t ht
    have h : t ⊆ s := mem_powerset.mp ht
    have eq : t ∩ M ∪ t \ M = t := by ext; simp
    have size : (t ∩ M).card + (t \ M).card = t.card := by
      rw [← card_union_of_disjoint (dis (show t ∩ M ⊆ M from inter_subset_right)
        (sdiff_subset_sdiff h (Subset.refl _))),eq]
    have a := card_le_card (show t ∩ M ⊆ M from inter_subset_right)
    have b := card_le_card (sdiff_subset_sdiff h (Subset.refl M))
    have d := card_le_card hM
    rw [card_sdiff_of_subset hM] at b
    dsimp only
    rw [eq,wt,wt,wt,card_sdiff_of_subset hM]
    rw [show s.card-t.card = M.card-(t ∩ M).card+(s.card-M.card-(t \ M).card) by omega,
      pow_add,← size,pow_add]
    ring

lemma prob_separate (p : ℝ) (hM : M ⊆ s) (hA : Reads M A) (hB : Reads (s \ M) B) :
    prob s p (fun u => A u ∧ B u) = prob M p A * prob (s \ M) p B := by
  unfold prob
  rw [avg_split p hM]
  unfold avg
  rw [sum_mul]
  apply sum_congr rfl
  intro u hu
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro v hv
  have e : A (u ∪ v) ↔ A u := by
    apply hA
    intro i hi
    have g : i ∉ v := fun h => (mem_sdiff.mp (mem_powerset.mp hv h)).2 hi
    simp [g]
  have g : B (u ∪ v) ↔ B v := by
    apply hB
    intro i hi
    have x : i ∉ u := fun h => (mem_sdiff.mp hi).2 (mem_powerset.mp hu h)
    simp [x]
  by_cases a : A u <;> by_cases b : B v <;> simp [ind,e,g,a,b]

lemma prob_local (p : ℝ) (hM : M ⊆ s) (hA : Reads M A) :
    prob s p A = prob M p A := by
  have h := prob_separate (B := fun _ => True) p hM hA (fun _ _ _ => Iff.rfl)
  simpa [prob,ind,avg_const] using h

lemma prob_indep (p : ℝ) (hM : M ⊆ s) (hN : N ⊆ s) (dis : Disjoint M N)
    (hA : Reads M A) (hB : Reads N B) :
    prob s p (fun u => A u ∧ B u) = prob s p A * prob s p B := by
  have sub : N ⊆ s \ M := fun _ h => mem_sdiff.mpr ⟨hN h,fun g => disjoint_left.mp dis g h⟩
  have e : Reads (s \ M) B := fun u v eq => hB u v (fun i hi => eq i (sub hi))
  rw [prob_separate p hM hA e,prob_local p hM hA,prob_local p hN hB,prob_local p sub hB]

theorem prob_cylinder (p : ℝ) (hM : M ⊆ s) (hN : N ⊆ s) (dis : Disjoint M N) :
    prob s p (fun u => M ⊆ u ∧ Disjoint u N) = p^M.card * (1-p)^N.card := by
  have a : Reads M (fun u => M ⊆ u) := by
    intro u v h
    exact ⟨fun g _ hi => (h _ hi).mp (g hi),fun g _ hi => (h _ hi).mpr (g hi)⟩
  have b : Reads N (fun u => Disjoint u N) := by
    intro u v h
    simp only [disjoint_left]
    grind
  rw [prob_indep p hM hN dis a b,prob_require _ _ hM,prob_avoid _ _ hN]

omit [DecidableEq E] in
theorem prob_or_eq (s : Finset E) (p : ℝ) (A B : Finset E → Prop) :
    prob s p (fun u => A u ∨ B u) =
      prob s p A + prob s p B - prob s p (fun u => A u ∧ B u) := by
  unfold prob avg
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  by_cases a : A u <;> by_cases b : B u <;> simp [ind,a,b]
end RT
