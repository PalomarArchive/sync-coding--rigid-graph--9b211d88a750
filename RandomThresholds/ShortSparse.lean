module

public import RandomThresholds.ShortGeometry

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}


variable {u : Finset (Edge n)} {f : Fin n → Fin n} {x y z : Fin n}

lemma neigh : y ∈ nbrs (net false u) x ↔ net false u x y := by simp [nbrs]

lemma moved_not_fixed (a : x ∈ moved f) : x ∉ fixed f :=
  fun b => mem_moved.mp a (mem_fixed.mp b)

lemma sparse_fixed (h : Safe u) (hf : Pres (net false u) f) (hx : x ∈ moved f) :
    (nbrs (net false u) x ∩ fixed f).card ≤ 3 :=
  (card_le_card (sparse_common hf x)).trans (codegree_three h (mem_moved.mp hx).symm)

lemma highMoved_degree (h : Safe u) (hf : Pres (net false u) f) (hx : x ∈ highMoved u f) :
    26 ≤ hits false (u ∩ inside (highMoved u f)) x := by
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


theorem moved_low (h : Safe u) (t : ThinSets u) (hf : Pres (net false u) f)
    (small : Tiny (moved f)) (hx : x ∈ moved f) : lowAt u x := by
  by_contra a
  let W := highMoved u f
  have sub : W ⊆ moved f := filter_subset _ _
  have tiny : Tiny W := le_trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (by positivity : 0 ≤ L n^16)) small
  have e := t W ⟨x,mem_filter.mpr ⟨hx,a⟩⟩ tiny
  have b : 26*W.card ≤ 2*(u ∩ inside W).card := by
    apply le_trans _ (hits_sum _ W)
    calc
      _ = ∑ _x ∈ W, 26 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun _ g => highMoved_degree h hf g
  omega

lemma other_fixed (h : Safe u) (l : ∀ x ∈ moved f, lowAt u x) (hx : x ∈ moved f)
    (hy : y ∈ moved f) (a : net false u x y) (b : net false u x z) (d : z ≠ y) :
    z ∈ fixed f := by
  refine (fixed_or_moved _ _).resolve_right fun hz => ?_
  exact h.no_three (x:=x) ⟨y,a,Or.inr (net_symm _ _ a)⟩ ⟨y,a,Or.inl rfl⟩
    ⟨z,b,Or.inl rfl⟩ (l _ hx) (l _ hy) (l _ hz) a.1 b.1 d.symm

lemma has_other (e : 2 ≤ hits false u x) (y : Fin n) : ∃ z, net false u x z ∧ z ≠ y := by
  by_contra! g
  have s : nbrs (net false u) x ⊆ {y} := fun z h => mem_singleton.mpr (g z (neigh.mp h))
  have b := card_le_card s
  rw [nbrs_hits,card_singleton] at b
  omega

lemma no_linked_pair (h : Safe u) (hf : Proper (net false u) f)
    (hx : x ∈ moved f) (hy : y ∈ moved f) (a : net false u x y)
    (l : lowAt u x) (r : lowAt u y) {i j : Fin n}
    (b : net false u x i) (c : net false u y j) (fi : i ∈ fixed f) (fj : j ∈ fixed f) :
    False := by
  have g := hf.1 a
  have d := hf.1 b
  have e := hf.1 c
  rw [mem_fixed.mp fi] at d
  rw [mem_fixed.mp fj] at e
  have fy : f y ∈ fixed f := mem_fixed.mpr (hf.2.1 y)
  have fx : f x ∈ fixed f := mem_fixed.mpr (hf.2.1 x)
  have m : Linked u {f y} := by simp [Linked]
  have m₁ := m.add (mem_singleton_self _) g
  have m₂ := m₁.add (mem_insert_self _ _) (net_symm _ _ d)
  have m₃ := m₂.add (y:=f y) (by simp) (net_symm _ _ e)
  have m₄ := m₃.add (y:=i) (by simp) b
  have ne : x ≠ j := fun v => moved_not_fixed hx (v.symm ▸ fj)
  have sub : ({j,i,f x,f y} : Finset (Fin n)) ⊆ fixed f := by
    simp [insert_subset_iff,fx,fy,fi,fj]
  have nm : y ∉ ({x,j,i,f x,f y} : Finset (Fin n)) := by
    intro v
    exact moved_not_fixed hy (sub ((mem_insert.mp v).resolve_left a.1.symm))
  have z := m₄.close nm (mem_insert_self _ _) (by simp) ne (net_symm _ _ a) c
  have cc : ({y,x,j,i,f x,f y} : Finset (Fin n)).card ≤ 6 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by simp)) 1)) 1)) 1)) 1)
  have v := h {y,x,j,i,f x,f y} (by omega) {x,y} (by simp [insert_subset_iff])
    (by simp [a.1]) (by simp [l,r])
  rw [card_pair a.1] at v
  omega

theorem independent_moved (h : Safe u) (t : ThinSets u) (hf : Proper (net false u) f)
    (small : Tiny (moved f)) (hx : x ∈ moved f) (hy : y ∈ moved f)
    (dx : 2 ≤ hits false u x) (dy : 2 ≤ hits false u y) : ¬net false u x y := by
  intro a
  have l : ∀ x ∈ moved f, lowAt u x := fun _ => moved_low h t hf.1 small
  obtain ⟨i,b,d⟩ := has_other dx y
  obtain ⟨j,c,e⟩ := has_other dy x
  exact no_linked_pair h hf hx hy a (l _ hx) (l _ hy) b c (other_fixed h l hx hy a b d)
    (other_fixed h l hy hx (net_symm _ _ a) c e)

end RT.Short
