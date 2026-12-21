module

public import RandomThresholds.ShortSparse

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}


variable {u : Finset (Edge n)} {f : Fin n → Fin n} {x y z : Fin n}

lemma dense_fiber_limit (h : Safe u) (hf : Pres (Comp (net false u)) f) : FiberLimit f 3 := by
  apply fiber_limit (fun _ e => e.1 rfl) hf
  rw [comp_invol net_loop]
  exact local_clique h

lemma dense_few_fixed (h : Safe u) (hf : Pres (Comp (net false u)) f)
    (hy : y ∈ targets f) : (nbrs (net false u) y ∩ fixed f).card ≤ 3 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  apply le_trans _ (codegree_three h (mem_moved.mp hx))
  apply card_le_card
  intro z hz
  obtain ⟨a,b⟩ := mem_inter.mp hz
  have e := (mem_filter.mp a).2
  exact mem_common.mpr ⟨e,dense_reverse hf hx b e⟩


def portion (f : Fin n → Fin n) (V : Finset (Fin n)) := V ∪ V.biUnion (Preimages f)

lemma portion_size (h : Safe u) (hf : Pres (Comp (net false u)) f)
    (hi : Idempotent f) {V : Finset (Fin n)} (a : V ⊆ targets f) :
    (portion f V).card ≤ 3*V.card := by
  have b : (V.biUnion (Preimages f)).card ≤ 2*V.card := by
    apply card_biUnion_le.trans
    exact (sum_le_sum fun _ e => target_preimage (dense_fiber_limit h hf) hi
      (a e)).trans (by simp [mul_comm])
  unfold portion
  exact (card_union_le _ _).trans (by omega)

lemma portion_active (f : Fin n → Fin n) : portion f (targets f) = active f := by
  unfold portion active
  congr 1
  apply Subset.antisymm
  · intro x hx
    obtain ⟨y,_,b⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp b).1
  intro x hx
  exact mem_biUnion.mpr ⟨f x,mem_image_of_mem _ hx,mem_filter.mpr ⟨hx,rfl⟩⟩

lemma dense_active_size (h : Safe u) (hf : Pres (Comp (net false u)) f)
    (hi : Idempotent f) : (active f).card ≤ 3*(targets f).card := by
  rw [← portion_active]
  exact portion_size h hf hi (Subset.refl _)

lemma dense_degree (h : Safe u) (hf : Pres (Comp (net false u)) f)
    (hi : Idempotent f) (hy : y ∈ highTargets u f) :
    22 ≤ hits false (u ∩ inside (portion f (highTargets u f))) y := by
  rw [← hits_inside (W:=portion f (highTargets u f)) (mem_union_left _ hy)]
  let V := (lowTargets u f).filter (near u y)
  have a : V.card ≤ 2 := by
    apply at_most_two
    intro i ai j aj k ak
    exact h.no_three (mem_filter.mp ai).2 (mem_filter.mp aj).2 (mem_filter.mp ak).2
      (mem_filter.mp (mem_filter.mp ai).1).2 (mem_filter.mp (mem_filter.mp aj).1).2
      (mem_filter.mp (mem_filter.mp ak).1).2
  have b := portion_size h hf hi (V:=V)
    (fun _ g => (mem_filter.mp (mem_filter.mp g).1).1)
  let N := nbrs (net false u) y
  let W := portion f (highTargets u f)
  have sub : N ⊆ (N ∩ fixed f) ∪ (N ∩ W) ∪ portion f V := by
    intro z hz
    rcases fixed_or_moved f z with g|g
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hz,g⟩))
    have t : f z ∈ targets f := mem_image_of_mem _ g
    have m : z ∈ Preimages f (f z) := mem_filter.mpr ⟨g,rfl⟩
    by_cases l : lowAt u (f z)
    · have v : f z ∈ V := mem_filter.mpr ⟨mem_filter.mpr ⟨t,l⟩,z,neigh.mp hz,
        Or.inr (net_symm _ _ (dense_target_edge hf hi g))⟩
      exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨_,v,m⟩))
    have v : f z ∈ highTargets u f := mem_filter.mpr ⟨t,l⟩
    exact mem_union_left _ (mem_union_right _ (mem_inter.mpr
      ⟨hz,mem_union_right _ (mem_biUnion.mpr ⟨_,v,m⟩)⟩))
  have d := (card_le_card sub).trans (card_union_le _ _)
  have e := card_union_le (N ∩ fixed f) (N ∩ W)
  have r := dense_few_fixed h hf (mem_filter.mp hy).1
  have g := (mem_filter.mp hy).2
  unfold lowAt at g
  rw [← nbrs_hits] at g
  unfold N W at d e
  omega

theorem target_low (h : Safe u) (t : ThinSets u) (hf : Proper (Comp (net false u)) f)
    (small : Tiny (active f)) (hy : y ∈ targets f) : lowAt u y := by
  by_contra l
  let V := highTargets u f
  let W := portion f V
  have sub : W ⊆ active f := by
    rw [← portion_active]
    exact union_subset_union (filter_subset _ _) (biUnion_subset_biUnion_of_subset_left _
      (filter_subset _ _))
  have tiny : Tiny W := le_trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (by positivity : 0 ≤ L n^16)) small
  have a := t W ⟨y,mem_union_left _ (mem_filter.mpr ⟨hy,l⟩)⟩ tiny
  have b : W.card ≤ 3*V.card := portion_size h hf.1 hf.2.1 (filter_subset _ _)
  have c : 22*V.card ≤ 2*(u ∩ inside W).card := by
    apply le_trans _ (hits_sum _ V)
    calc
      _ = ∑ _x ∈ V, 22 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun _ e => dense_degree h hf.1 hf.2.1 e
  omega


def Dominant (u : Finset (Edge n)) (x y : Fin n) :=
  net false u y x ∧ ∀ z, net false u y z → z ≠ x → net false u x z

lemma dense_step (hf : Proper (Comp (net false u)) f) (hx : x ∈ moved f)
    (g : ¬ Dominant u x (f x)) :
    ∃ v ∈ moved f, net false u (f x) v ∧ f x ≠ f v := by
  have a := dense_target_edge hf.1 hf.2.1 hx
  unfold Dominant at g
  replace g := mt (And.intro a) g
  push Not at g
  obtain ⟨v,e,d,b⟩ := g
  have m := (fixed_or_moved f v).resolve_left fun t => b (dense_reverse hf.1 hx t e)
  exact ⟨v,m,e,fun j => b (dense_fiber_pair hf.1 j d.symm)⟩

theorem dense_fold (h : Safe u) (t : ThinSets u) (hf : Proper (Comp (net false u)) f)
    (small : Tiny (active f)) : ∃ x ∈ moved f, Dominant u x (f x) := by
  by_contra! a
  have l (x) (g : x ∈ moved f) : lowAt u (f x) :=
    target_low h t hf small (mem_image_of_mem _ g)
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero (mt moved_zero.mp hf.2.2))
  obtain ⟨v,hv,e,d⟩ := dense_step hf hx (a x hx)
  obtain ⟨z,hz,g,b⟩ := dense_step hf hv (a v hv)
  have i := dense_target_edge hf.1 hf.2.1 hv
  have j := dense_target_edge hf.1 hf.2.1 hz
  have r : f x = f z := by
    by_contra c
    exact h.no_three (x:=f v) ⟨v,i,Or.inr (net_symm _ _ e)⟩
      ⟨v,i,Or.inr (net_symm _ _ i)⟩ ⟨z,g,Or.inr (net_symm _ _ j)⟩
      (l _ hx) (l _ hv) (l _ hz) d c b
  rw [← r] at j
  have s := low_pair h d (l _ hx) (l _ hv)
  have k := card_le_one.mp (show (common u (f x) (f v)).card ≤ 1 by omega)
    v (mem_common.mpr ⟨e,i⟩) z (mem_common.mpr ⟨j,g⟩)
  exact d (r.trans (congrArg f k.symm))

end RT.Short
