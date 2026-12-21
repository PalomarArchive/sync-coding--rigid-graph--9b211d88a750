module

public import RandomThresholds.SmallSubsets

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {u : Finset (Edge n)} {f : Fin n → Fin n} {x y z : Fin n}

def Preimages (f : Fin n → Fin n) (y : Fin n) := (moved f).filter fun x => f x = y
def lowTargets (u : Finset (Edge n)) (f : Fin n → Fin n) :=
  (targets f).filter (lowAt u)
def highTargets (u : Finset (Edge n)) (f : Fin n → Fin n) :=
  (targets f).filter (fun y => ¬ lowAt u y)
def active (f : Fin n → Fin n) := targets f ∪ moved f

lemma targets_decompose (u : Finset (Edge n)) (f : Fin n → Fin n) :
    (lowTargets u f).card + (highTargets u f).card = (targets f).card :=
  card_filter_add_card_filter_not (s := targets f) (lowAt u)

lemma fixed_or_moved (f : Fin n → Fin n) (i : Fin n) : i ∈ fixed f ∨ i ∈ moved f := by
  simp [mem_fixed,mem_moved,em]

lemma active_disjoint (hi : Idempotent f) : Disjoint (targets f) (moved f) := by
  exact disjoint_left.mpr fun _ h g => mem_moved.mp g (mem_fixed.mp (targets_fixed hi h))

lemma dense_fiber_limit (h : LocallySparse u) (hf : Pres (Comp (net false u)) f) : FiberLimit f 3 := by
  apply fiber_limit (fun _ e => e.1 rfl) hf
  rw [comp_invol net_loop]
  exact local_clique h

lemma dense_fiber_pair (hf : Pres (Comp (net false u)) f) (e : f x = f y) (ne : x ≠ y) :
    net false u x y := by
  by_contra a
  exact (hf (show Comp (net false u) x y from ⟨ne,a⟩)).1 e

lemma dense_target_edge (hf : Pres (Comp (net false u)) f) (hi : Idempotent f)
    (hx : x ∈ moved f) : net false u (f x) x :=
  dense_fiber_pair hf (hi x) (mem_moved.mp hx)

lemma dense_reverse (hf : Pres (Comp (net false u)) f) (hx : x ∈ moved f)
    (hz : z ∈ fixed f) (he : net false u (f x) z) : net false u x z := by
  have ne : x ≠ z := by rintro rfl; exact mem_moved.mp hx (mem_fixed.mp hz)
  by_contra a
  have g := hf (show Comp (net false u) x z from ⟨ne,a⟩)
  rw [mem_fixed.mp hz] at g
  exact g.2 he

lemma dense_few_fixed (h : LocallySparse u) (hf : Pres (Comp (net false u)) f)
    (hy : y ∈ targets f) : (nbrs (net false u) y ∩ fixed f).card ≤ 2 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  apply le_trans _ (codegree_two h (mem_moved.mp hx))
  apply card_le_card
  intro z hz
  obtain ⟨a,b⟩ := mem_inter.mp hz
  have e := (mem_filter.mp a).2
  exact mem_common.mpr ⟨e,dense_reverse hf hx b e⟩

lemma low_target_neighbors (h : LocallySparse u) (hf : Pres (Comp (net false u)) f)
    (hi : Idempotent f) (hy : y ∈ lowTargets u f) : nbrs (net false u) y ⊆ moved f := by
  obtain ⟨a,l⟩ := mem_filter.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp a
  intro z hz
  rcases fixed_or_moved f z with g|g
  · have e := (mem_filter.mp hz).2
    have b := mem_common.mpr ⟨e,dense_reverse hf hx g e⟩
    rw [low_no_triangle h l (dense_target_edge hf hi hx)] at b
    simp at b
  · exact g

lemma low_preimage (h : LocallySparse u) (hf : Pres (Comp (net false u)) f)
    (hi : Idempotent f) (hy : y ∈ lowTargets u f) : (Preimages f y).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx z hz
  obtain ⟨xm,fx⟩ := mem_filter.mp hx
  obtain ⟨zm,fz⟩ := mem_filter.mp hz
  by_contra ne
  have a := dense_target_edge hf hi xm
  have b := dense_target_edge hf hi zm
  rw [fx] at a
  rw [fz] at b
  have g := mem_common.mpr ⟨b,dense_fiber_pair hf (fx.trans fz.symm) ne⟩
  rw [low_no_triangle h (mem_filter.mp hy).2 a] at g
  simp at g

lemma target_preimage (hb : FiberLimit f 3) (hi : Idempotent f) (hy : y ∈ targets f) :
    (Preimages f y).card ≤ 2 := by
  have fy := mem_fixed.mp (targets_fixed hi hy)
  have ne : y ∉ Preimages f y := fun h => mem_moved.mp (mem_filter.mp h).1 fy
  have sub : insert y (Preimages f y) ⊆ fiber f y :=
    insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_univ _,fy⟩,
      fun i h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩
  have a := (card_le_card sub).trans (hb y)
  rw [card_insert_of_notMem ne] at a
  omega

lemma dense_moved_count (h : LocallySparse u) (hf : Pres (Comp (net false u)) f)
    (hi : Idempotent f) :
    (moved f).card ≤ (lowTargets u f).card + 2*(highTargets u f).card := by
  have sub : moved f ⊆ (lowTargets u f).biUnion (Preimages f) ∪ (highTargets u f).biUnion (Preimages f) := by
    intro x hx
    have e : f x ∈ targets f := mem_image_of_mem _ hx
    have g : x ∈ Preimages f (f x) := mem_filter.mpr ⟨hx,rfl⟩
    by_cases a : lowAt u (f x)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨f x,mem_filter.mpr ⟨e,a⟩,g⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨f x,mem_filter.mpr ⟨e,a⟩,g⟩)
  apply ((card_le_card sub).trans (card_union_le _ _)).trans
  apply Nat.add_le_add
  · apply card_biUnion_le.trans
    exact (sum_le_sum fun _ e => low_preimage h hf hi e).trans (by simp)
  · apply card_biUnion_le.trans
    exact (sum_le_sum fun _ e => target_preimage (dense_fiber_limit h hf) hi
      (mem_filter.mp e).1).trans (by simp [highTargets,mul_comm])
end RT
