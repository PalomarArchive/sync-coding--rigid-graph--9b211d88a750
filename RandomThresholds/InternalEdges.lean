module

public import RandomThresholds.RetractionMaps

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {S : Finset (Fin n)} {i j : Fin n}

def inside (S : Finset (Fin n)) := edges false n \ touched false (univ \ S)

lemma inside_sub (S : Finset (Fin n)) : inside S ⊆ edges false n := sdiff_subset

lemma mem_inside {e : Edge n} :
    e ∈ inside S ↔ e ∈ edges false n ∧ e.1 ∈ S ∧ e.2 ∈ S := by
  rw [inside,Finset.mem_sdiff,touched]
  constructor
  · rintro ⟨h,g⟩
    refine ⟨h,?_,?_⟩
    · by_contra e₁
      exact g (mem_biUnion.mpr ⟨e.1,mem_sdiff.mpr ⟨mem_univ _,e₁⟩,mem_filter.mpr ⟨h,Or.inl rfl⟩⟩)
    · by_contra e₂
      exact g (mem_biUnion.mpr ⟨e.2,mem_sdiff.mpr ⟨mem_univ _,e₂⟩,mem_filter.mpr ⟨h,Or.inr rfl⟩⟩)
  · rintro ⟨h,g,f⟩
    refine ⟨h,fun a => ?_⟩
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp a
    apply (mem_sdiff.mp hi).2
    rcases (mem_filter.mp he).2 with rfl|rfl <;> assumption

lemma key_inside (h : i ≠ j) :
    key false i j ∈ inside S ↔ i ∈ S ∧ j ∈ S := by
  rw [mem_inside,and_iff_right (key_mem false h)]
  rcases le_total i j with he|he
  · simp [key,he]
  · simp [key,he,and_comm]

lemma inside_size (S : Finset (Fin n)) : ((inside S).card:ℝ) = S.card*((S.card:ℝ)-1)/2 := by
  have h : S.card ≤ n := by simpa using card_le_univ S
  rw [inside,card_sdiff_of_subset (touched_sub _ _),Nat.cast_sub (card_le_card (touched_sub _ _)),
    touched_size,edges_G,Nat.cast_choose_two,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_fin,Nat.cast_sub h]
  norm_num [b]
  ring

lemma inside_card (S : Finset (Fin n)) : (inside S).card = S.card.choose 2 := by
  apply Nat.cast_injective (R := ℝ)
  rw [inside_size,Nat.cast_choose_two]

def CliqueOn (R : Network (Fin n)) (U : Finset (Fin n)) :=
  ∀ i ∈ U, ∀ j ∈ U, i ≠ j → R i j

def CliqueLimit (R : Network (Fin n)) (B : ℕ) :=
  ∀ U, CliqueOn R U → U.card ≤ B

lemma CliqueOn.sub {R : Network (Fin n)} {U : Finset (Fin n)} (h : CliqueOn R U) (e : S ⊆ U) :
    CliqueOn R S := fun i hi j hj => h i (e hi) j (e hj)

lemma clique_iff {u : Finset (Edge n)} : CliqueOn (net false u) S ↔ inside S ⊆ u := by
  constructor
  · intro h e he
    obtain ⟨a,b,c⟩ := mem_inside.mp he
    have g := (h _ b _ c (edge_ne a)).2
    rwa [edge_key a] at g
  · exact fun h _ hi _ hj ne => ⟨ne,h ((key_inside ne).mpr ⟨hi,hj⟩)⟩

lemma clique_restriction {u v : Finset (Edge n)} {B : ℕ} (h : CliqueLimit (net false u) B)
    (e : v ⊆ u) : CliqueLimit (net false v) B :=
  fun _ a => h _ (clique_iff.mpr ((clique_iff.mp a).trans e))

lemma clique_bound (n B : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    law false n p (fun R => ¬ CliqueLimit R B) ≤ (n:ℝ)^B*p^(B.choose 2) := by
  have g := cover_bound (edges false n) hp (powersetCard B (univ : Finset (Fin n)))
    (fun u => ¬ CliqueLimit (net false u) B) (fun S u => inside S ⊆ u) (p^(B.choose 2)) (by
      intro u _ h
      unfold CliqueLimit at h
      push Not at h
      obtain ⟨U,hU,hu⟩ := h
      obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hu.le
      exact ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hs⟩,clique_iff.mp (hU.sub hS)⟩) (by
        intro S hS
        rw [prob_require _ _ (inside_sub S),inside_card,(mem_powersetCard.mp hS).2])
  rw [card_powersetCard,card_univ,Fintype.card_fin] at g
  exact g.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.choose_le_pow n B) (pow_nonneg hp.1 _))
end RT
