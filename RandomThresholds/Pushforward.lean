module

public import RandomThresholds.StarTrials

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {E I : Type*} [DecidableEq I] {s : Finset E} {t : Finset I}
  {r p : ℝ} {g : Finset E → Finset I}

lemma prob_forbid_step (s : Finset E) (p : ℝ) (g : Finset E → Finset I)
    (A B : Finset I) (i : I) :
    prob s p (fun u => A ⊆ g u ∧ Disjoint (g u) (insert i B)) =
      prob s p (fun u => A ⊆ g u ∧ Disjoint (g u) B) -
        prob s p (fun u => insert i A ⊆ g u ∧ Disjoint (g u) B) := by
  unfold prob avg
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  by_cases a : i ∈ g u <;> by_cases b : A ⊆ g u <;>
    simp [ind,disjoint_insert_right,insert_subset_iff,a,b]

lemma prob_push_cylinder (h : ∀ A ⊆ t, prob s p (fun u => A ⊆ g u) = r^A.card)
    (A B : Finset I) (ha : A ⊆ t) (hb : B ⊆ t) :
    prob s p (fun u => A ⊆ g u ∧ Disjoint (g u) B) =
    prob t r (fun u => A ⊆ u ∧ Disjoint u B) := by
  induction B using Finset.induction_on generalizing A with
  | empty => simp [h A ha,prob_require _ _ ha]
  | @insert i B hi ih =>
    obtain ⟨e,sub⟩ := insert_subset_iff.mp hb
    have step := prob_forbid_step t r id A B i
    simp only [id_eq] at step
    rw [prob_forbid_step,step,ih A ha sub,ih (insert i A) (insert_subset_iff.mpr ⟨e,ha⟩) sub]

lemma eq_iff_cylinder {A B : Finset I} (ha : A ⊆ t) (hb : B ⊆ t) :
    B = A ↔ A ⊆ B ∧ Disjoint B (t \ A) := by
  rw [disjoint_left]
  constructor
  · rintro rfl; simp; grind
  · rintro ⟨h,e⟩
    exact Subset.antisymm (fun i hi => by
      by_contra hn
      exact e hi (mem_sdiff.mpr ⟨hb hi,hn⟩)) h

lemma prob_push_atom (hg : ∀ u, u ⊆ s → g u ⊆ t)
    (h : ∀ A ⊆ t, prob s p (fun u => A ⊆ g u) = r^A.card) (A : Finset I) (ha : A ⊆ t) :
    prob s p (fun u => g u = A) = wt t r A := by
  rw [← prob_atom _ _ ha]
  apply Eq.trans (prob_congr _ _ (fun u hu => eq_iff_cylinder ha (hg u hu)))
  rw [prob_push_cylinder h A (t \ A) ha sdiff_subset]
  exact prob_congr _ _ fun _ hu => (eq_iff_cylinder ha hu).symm

theorem prob_push (hg : ∀ u, u ⊆ s → g u ⊆ t)
    (h : ∀ A ⊆ t, prob s p (fun u => A ⊆ g u) = r^A.card) (P : Finset I → Prop) :
    prob s p (fun u => P (g u)) = prob t r P := by
  calc
    _ = ∑ A ∈ t.powerset, prob s p (fun u => g u = A) * ind (P A) := by
      unfold prob avg
      simp_rw [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro u hu
      rw [sum_eq_single_of_mem (g u) (mem_powerset.mpr (hg u (mem_powerset.mp hu)))]
      · simp [ind]
      · intro v _ hv
        simp [ind,hv.symm]
    _ = _ := sum_congr rfl fun A hA => by rw [prob_push_atom hg h A (mem_powerset.mp hA)]
end RT
