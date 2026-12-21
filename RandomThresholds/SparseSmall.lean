module

public import RandomThresholds.DenseConclusion

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {u : Finset (Edge n)} {f : Fin n → Fin n} {x y : Fin n}

def highMoved (u : Finset (Edge n)) (f : Fin n → Fin n) := (moved f).filter fun x => ¬lowAt u x

lemma sparse_common (hf : Pres (net false u) f) (x : Fin n) :
    nbrs (net false u) x ∩ fixed f ⊆ common u x (f x) := by
  intro y hy
  obtain ⟨e,g⟩ := mem_inter.mp hy
  have a := (mem_filter.mp e).2
  have b := hf a
  rw [mem_fixed.mp g] at b
  exact mem_common.mpr ⟨a,b⟩

lemma sparse_fixed (h : LocallySparse u) (hf : Pres (net false u) f) (hx : x ∈ moved f) :
    (nbrs (net false u) x ∩ fixed f).card ≤ 2 :=
  (card_le_card (sparse_common hf x)).trans (codegree_two h (mem_moved.mp hx).symm)

lemma highMoved_nonempty (h : LocallySparse u) (hf : Proper (net false u) f) (g : twoPlus false u) :
    (highMoved u f).Nonempty := by
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero (mt moved_zero.mp hf.2.2))
  by_cases l : lowAt u x
  · have e := (card_le_card (sparse_common hf.1 x)).trans (low_codegree h (mem_moved.mp hx).symm l)
    have a : 2 ≤ (nbrs (net false u) x).card := by rw [nbrs_hits]; exact g x
    have ex : ¬nbrs (net false u) x ⊆ fixed f := by
      intro b
      rw [inter_eq_left.mpr b] at e
      omega
    obtain ⟨y,hy,ne⟩ := not_subset.mp ex
    have b := (mem_filter.mp hy).2
    exact ⟨y,mem_filter.mpr ⟨(fixed_or_moved f y).resolve_left ne,
      fun ly => (low_apart h b.1 l ly).1 b⟩⟩
  · exact ⟨x,mem_filter.mpr ⟨hx,l⟩⟩

lemma low_neighbors (h : LocallySparse u) (x : Fin n) :
    ((nbrs (net false u) x).filter (lowAt u)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  by_contra ne
  obtain ⟨e,l⟩ := mem_filter.mp ha
  obtain ⟨g,r⟩ := mem_filter.mp hb
  have c := mem_common.mpr ⟨net_symm _ _ (mem_filter.mp e).2,net_symm _ _ (mem_filter.mp g).2⟩
  rw [(low_apart h ne l r).2] at c
  simp at c

lemma highMoved_degree (h : LocallySparse u) (hf : Pres (net false u) f) (hx : x ∈ highMoved u f) :
    28 ≤ hits false (u ∩ inside (highMoved u f)) x := by
  rw [← hits_inside hx]
  let N := nbrs (net false u) x
  have sub : N ⊆ (N ∩ highMoved u f) ∪ (N ∩ fixed f) ∪ N.filter (lowAt u) := by
    intro y hy
    by_cases e : lowAt u y
    · exact mem_union_right _ (mem_filter.mpr ⟨hy,e⟩)
    apply mem_union_left
    rcases fixed_or_moved f y with a|a
    · exact mem_union_right _ (mem_inter.mpr ⟨hy,a⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨hy,mem_filter.mpr ⟨a,e⟩⟩)
  have b := (card_le_card sub).trans (card_union_le _ _)
  have c := card_union_le (N ∩ highMoved u f) (N ∩ fixed f)
  obtain ⟨a,e⟩ := mem_filter.mp hx
  have g := sparse_fixed h hf a
  have t := low_neighbors h x
  unfold lowAt at e
  rw [← nbrs_hits] at e
  unfold N at b c
  omega

theorem sparse_not_tiny (h : GoodLocal u) (hf : Proper (net false u) f) (g : twoPlus false u) :
    ¬ Tiny (moved f) := by
  intro small
  let W := highMoved u f
  have sub : W ⊆ moved f := filter_subset _ _
  have tiny : Tiny W := le_trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (by positivity : 0 ≤ L n^16)) small
  have e := h.2 W (highMoved_nonempty h.1 hf g) tiny
  have b : 28*W.card ≤ 2*(u ∩ inside W).card := by
    apply le_trans _ (hits_sum _ W)
    calc
      _ = ∑ _x ∈ W, 28 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun _ a => highMoved_degree h.1 hf.1 a
  omega
end RT
