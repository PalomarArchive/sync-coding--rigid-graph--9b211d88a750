module

public import RandomThresholds.DenseTargets

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {u : Finset (Edge n)} {f : Fin n → Fin n} {x y : Fin n}

lemma hits_inside {W : Finset (Fin n)} (hx : x ∈ W) :
    (nbrs (net false u) x ∩ W).card = hits false (u ∩ inside W) x := by
  rw [← nbrs_hits]
  congr 1
  ext y
  simp only [mem_inter,nbrs,mem_filter,mem_univ,true_and,net]
  by_cases ne : x = y
  · simp [ne]
  · rw [key_inside ne]
    tauto

lemma hits_at_least_two (hj : J false u = 0) (e : net false u x y) :
    2 ≤ (nbrs (net false u) x).card := by
  have a : 0 < (nbrs (net false u) x).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  by_contra! l
  have b := mem_leaves.mpr (show hits false u x = 1 by rw [← nbrs_hits];omega)
  rw [J,card_eq_zero] at hj
  simp [hj] at b

lemma dense_low_count (h : LocallySparse u) (hf : Pres (Comp (net false u)) f)
    (hi : Idempotent f) (hj : J false u = 0) :
    2*(lowTargets u f).card ≤ (moved f).card := by
  let N := nbrs (net false u)
  let W := lowTargets u f
  have sub : W.biUnion N ⊆ moved f := by
    intro i he
    obtain ⟨y,hy,g⟩ := mem_biUnion.mp he
    exact low_target_neighbors h hf hi hy g
  have d : Set.PairwiseDisjoint (W : Set (Fin n)) N := by
    intro i hi j hj ne
    exact disjoint_iff_inter_eq_empty.mpr (low_apart h ne (mem_filter.mp hi).2 (mem_filter.mp hj).2).2
  apply le_trans _ (card_le_card sub)
  rw [card_biUnion d]
  calc
    _ = ∑ _i ∈ W, 2 := by simp [W,mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro i he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp he).1
      exact hits_at_least_two hj (dense_target_edge hf hi hx)

lemma dense_high_count (h : LocallySparse u) (hf : Pres (Comp (net false u)) f)
    (hy : y ∈ highTargets u f) : 29 ≤ hits false (u ∩ inside (active f)) y := by
  obtain ⟨e,a⟩ := mem_filter.mp hy
  rw [← hits_inside (W := active f) (mem_union_left _ e)]
  let N := nbrs (net false u) y
  have sub : N ⊆ (N ∩ fixed f) ∪ (N ∩ active f) := by
    intro z hz
    rcases fixed_or_moved f z with g|g
    · exact mem_union_left _ (mem_inter.mpr ⟨hz,g⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hz,mem_union_right _ g⟩)
  have c := (card_le_card sub).trans (card_union_le _ _)
  have g := dense_few_fixed h hf e
  unfold lowAt at a
  rw [← nbrs_hits] at a
  unfold N at c
  omega

lemma dense_active_size (h : LocallySparse u) (hf : Pres (Comp (net false u)) f)
    (hi : Idempotent f) : (active f).card ≤ 3*(targets f).card := by
  have g := dense_moved_count h hf hi
  have e := targets_decompose u f
  rw [active,card_union_of_disjoint (active_disjoint hi)]
  omega

theorem dense_not_tiny (h : GoodLocal u) (hf : Proper (Comp (net false u)) f)
    (hj : J false u = 0) : ¬ Tiny (active f) := by
  intro tiny
  have nonempty : (active f).Nonempty := by
    have a : (moved f).card ≠ 0 := mt moved_zero.mp hf.2.2
    exact (card_pos.mp (Nat.pos_of_ne_zero a)).mono subset_union_right
  have a := h.2 _ nonempty tiny
  have g := dense_moved_count h.1 hf.1 hf.2.1
  have e := targets_decompose u f
  have r := dense_low_count h.1 hf.1 hf.2.1 hj
  have d : 29*(highTargets u f).card ≤ 2*(u ∩ inside (active f)).card := by
    apply le_trans _ (hits_sum _ (highTargets u f))
    calc
      _ = ∑ _x ∈ highTargets u f, 29 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun _ he => dense_high_count h.1 hf.1 he
  have b : (active f).card = (targets f).card + (moved f).card :=
    card_union_of_disjoint (active_disjoint hf.2.1)
  omega
end RT
