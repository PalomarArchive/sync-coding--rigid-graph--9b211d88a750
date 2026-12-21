module

public import RandomThresholds.RefinedAttainment

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

/-- There is at most one isolate and every other degree is at least two. -/
def jointDegree (d : Bool) (u : Finset (Edge n)) :=
  J d u = 0 ∧ FewIsolates (net d u)

/-- Delete vertex i and check the degrees of the other vertices. -/
def deletedGood (d : Bool) (i : Fin n) (u : Finset (Edge n)) :=
  ∀ j, i ≠ j → ¬ reducedFlag d (· ≤ 1) i j u

lemma alone_hits {i : Fin n} {u : Finset (Edge n)} :
    Alone d i u ↔ hits d u i = 0 := by
  simp [hits,Alone,disjoint_iff_inter_eq_empty]

lemma deleted_iff {i : Fin n} {u : Finset (Edge n)} (h : Alone d i u) :
    deletedGood d i u ↔ ∀ j, i ≠ j → 2 ≤ hits d u j := by
  have eq (j : Fin n) : u ∩ (star d j \ star d i) = u ∩ star d j := by
    ext x
    rw [Finset.mem_inter,Finset.mem_inter,Finset.mem_sdiff]
    exact ⟨fun e => ⟨e.1,e.2.1⟩,fun e => ⟨e.1,e.2,disjoint_left.mp h e.1⟩⟩
  simp only [deletedGood,reducedFlag,eq,hits]
  apply forall_congr'
  intro j
  exact imp_congr_right fun _ => by omega

lemma deleted_characterization (d : Bool) (i : Fin n) (u : Finset (Edge n)) :
    Alone d i u ∧ deletedGood d i u ↔ jointDegree d u ∧ i ∈ isoSet d u := by
  have a : Alone d i u ↔ i ∈ isoSet d u := alone_hits.trans hits_zero
  constructor
  · rintro ⟨h,b⟩
    have g := (deleted_iff h).mp b
    have e : ∀ j ∈ isoSet d u, j = i := by
      intro j hj
      by_contra v
      have := g j (Ne.symm v)
      rw [← hits_zero] at hj
      omega
    refine ⟨⟨?_,few_iff.mpr (card_le_one.mpr fun j hj k hk => (e j hj).trans (e k hk).symm)⟩,
      a.mp h⟩
    rw [J,card_eq_zero,eq_empty_iff_forall_notMem]
    intro j hj
    have t := mem_leaves.mp hj
    by_cases v : i = j
    · subst j
      exact zero_ne_one ((alone_hits.mp h).symm.trans t)
    · have := g j v
      omega
  · rintro ⟨⟨h,k⟩,hi⟩
    refine ⟨a.mpr hi,(deleted_iff (a.mpr hi)).mpr ?_⟩
    intro j hj
    have a : hits d u j ≠ 0 := fun e => hj
      (card_le_one.mp (few_iff.mp k) i hi j (hits_zero.mp e))
    have b : hits d u j ≠ 1 := by
      rw [J,card_eq_zero,eq_empty_iff_forall_notMem] at h
      exact fun e => h j (mem_leaves.mpr e)
    omega

lemma joint_indicator (d : Bool) (u : Finset (Edge n)) :
    ind (jointDegree d u) = ind (twoPlus d u) +
      ∑ i : Fin n, ind (Alone d i u ∧ deletedGood d i u) := by
  simp_rw [deleted_characterization]
  have t : twoPlus d u ↔ J d u = 0 ∧ isoNumber d u = 0 := by
    rw [twoPlus_iff,iso_num_net]
  by_cases h : jointDegree d u
  · by_cases e : isoNumber d u = 0
    · have g : isoSet d u = ∅ := card_eq_zero.mp e
      simp [ind,h,t,h.1,e,g]
    · have v : isoNumber d u = 1 := by have := few_iff.mp h.2;omega
      obtain ⟨i,hi⟩ := card_eq_one.mp v
      simp [ind,h,t,h.1,v,hi]
  · have a : ¬twoPlus d u := by
      intro w
      obtain ⟨b,c⟩ := t.mp w
      exact h ⟨b,few_iff.mpr (by omega)⟩
    simp [ind,h,a]

end RT
