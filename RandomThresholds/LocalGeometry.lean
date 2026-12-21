module

public import RandomThresholds.LocalLimit

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {u : Finset (Edge n)} {i j : Fin n} {M T : Finset (Fin n)}

def common (u : Finset (Edge n)) (i j : Fin n) :=
  nbrs (net false u) i ∩ nbrs (net false u) j

lemma mem_common {x : Fin n} : x ∈ common u i j ↔ net false u i x ∧ net false u j x := by
  simp [common,nbrs]

lemma key_cases {a b x y : Fin n} (h : key false a b = key false x y) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  simp [key,min_def,max_def] at h
  grind

lemma double_star (ne : i ≠ j) (h : M ⊆ common u i j) :
    2*M.card + (if net false u i j then 1 else 0) ≤
      (u ∩ inside (insert i (insert j M))).card := by
  let S := insert i (insert j M)
  let A := M.image (key false i) ∪ M.image (key false j)
  have dis : Disjoint (M.image (key false i)) (M.image (key false j)) := by
    apply disjoint_left.mpr
    intro e he g
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨y,hy,eq⟩ := mem_image.mp g
    rcases key_cases eq with a|a
    · exact ne a.1.symm
    · exact (mem_common.mp (h hx)).2.1 a.1
  have c : A.card = 2*M.card := by
    unfold A
    rw [card_union_of_disjoint dis,card_image_of_injective _ (key_inj _),
      card_image_of_injective _ (key_inj _),two_mul]
  have sub : A ⊆ u ∩ inside S := by
    intro e he
    rcases mem_union.mp he with a|b
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp a
      have g := (mem_common.mp (h hx)).1
      exact mem_inter.mpr ⟨g.2,(key_inside g.1).mpr ⟨mem_insert_self _ _,by simp [S,hx]⟩⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp b
      have g := (mem_common.mp (h hx)).2
      exact mem_inter.mpr ⟨g.2,(key_inside g.1).mpr ⟨by simp [S],by simp [S,hx]⟩⟩
  rw [← c]
  split
  · rename_i e
    have a : key false i j ∉ A := by
      intro h'
      rcases mem_union.mp h' with l|r
      · obtain ⟨x,hx,hg⟩ := mem_image.mp l
        exact (mem_common.mp (h hx)).2.1 (key_inj i hg).symm
      · obtain ⟨x,hx,hg⟩ := mem_image.mp r
        exact (mem_common.mp (h hx)).1.1 (key_inj j (hg.trans (key_swap j i))).symm
    rw [← card_insert_of_notMem a]
    exact card_le_card (insert_subset_iff.mpr ⟨mem_inter.mpr ⟨e.2,(key_inside ne).mpr
      ⟨by simp,by simp⟩⟩,sub⟩)
  · rw [add_zero]
    exact card_le_card sub

lemma local_common_aux (h : LocallySparse u) (ne : i ≠ j)
    (ht : T ⊆ {i,j}) (lo : ∀ x ∈ T, lowAt u x) (sub : M ⊆ common u i j) (hm : M.card ≤ 3) :
    M.card + (if net false u i j then 1 else 0) + T.card ≤ 2 := by
  have e : (insert i (insert j M)).card ≤ M.card+2 := by
    have a := card_insert_le i (insert j M)
    have b := card_insert_le j M
    omega
  have g := h (insert i (insert j M)) (by omega) T
    (ht.trans (by simp [insert_subset_iff]))
    ((card_le_card ht).trans (by simp [ne])) lo
  have a := double_star ne sub
  omega

theorem local_common (h : LocallySparse u) (ne : i ≠ j)
    (ht : T ⊆ {i,j}) (lo : ∀ x ∈ T, lowAt u x) :
    (common u i j).card + (if net false u i j then 1 else 0) + T.card ≤ 2 := by
  by_cases e : (common u i j).card ≤ 3
  · exact local_common_aux h ne ht lo (Subset.refl _) e
  obtain ⟨M,hm,c⟩ := exists_subset_card_eq (show 3 ≤ (common u i j).card by omega)
  have a := local_common_aux h ne ht lo hm c.le
  omega

theorem codegree_two (h : LocallySparse u) (ne : i ≠ j) : (common u i j).card ≤ 2 := by
  have e := local_common h ne (empty_subset _) (by simp)
  omega

theorem low_codegree (h : LocallySparse u) (ne : i ≠ j) (l : lowAt u i) :
    (common u i j).card ≤ 1 := by
  have e := local_common h ne (T := {i}) (by simp) (by simpa using l)
  rw [card_singleton] at e
  omega

theorem low_no_triangle (h : LocallySparse u) (l : lowAt u i) (a : net false u i j) :
    common u i j = ∅ := by
  have e := local_common h a.1 (T := {i}) (by simp) (by simpa using l)
  rw [card_singleton,ite_eq_left a] at e
  exact card_eq_zero.mp (by omega)

theorem low_apart (h : LocallySparse u) (ne : i ≠ j) (l : lowAt u i) (r : lowAt u j) :
    ¬net false u i j ∧ common u i j = ∅ := by
  have e := local_common h ne (Subset.refl _) (by simp [l,r])
  rw [card_pair ne] at e
  constructor
  · intro a
    rw [ite_eq_left a] at e
    omega
  · exact card_eq_zero.mp (by omega)
end RT
