module

public import RandomThresholds.ShortPatterns

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}

variable {u : Finset (Edge n)} {x y i j : Fin n} {M T : Finset (Fin n)}

lemma local_common_aux (h : Safe u) (ne : i ≠ j)
    (ht : T ⊆ {i,j}) (lo : ∀ x ∈ T, lowAt u x) (sub : M ⊆ common u i j) (hm : M.card ≤ 4) :
    M.card + (if net false u i j then 1 else 0) + T.card ≤ 3 := by
  have e : (insert i (insert j M)).card ≤ M.card+2 := by
    have a := card_insert_le i (insert j M)
    have b := card_insert_le j M
    omega
  have g := h (insert i (insert j M)) (by omega) T
    (ht.trans (by simp [insert_subset_iff]))
    ((card_le_card ht).trans (by simp [ne])) lo
  have a := double_star ne sub
  omega

theorem local_common (h : Safe u) (ne : i ≠ j)
    (ht : T ⊆ {i,j}) (lo : ∀ x ∈ T, lowAt u x) :
    (common u i j).card + (if net false u i j then 1 else 0) + T.card ≤ 3 := by
  by_cases e : (common u i j).card ≤ 4
  · exact local_common_aux h ne ht lo (Subset.refl _) e
  obtain ⟨M,hm,c⟩ := exists_subset_card_eq (show 4 ≤ (common u i j).card by omega)
  have a := local_common_aux h ne ht lo hm c.le
  omega

theorem codegree_three (h : Safe u) (ne : i ≠ j) : (common u i j).card ≤ 3 := by
  have e := local_common h ne (empty_subset _) (by simp)
  omega

theorem low_codegree (h : Safe u) (ne : i ≠ j) (l : lowAt u i) :
    (common u i j).card ≤ 2 := by
  have e := local_common h ne (T := {i}) (by simp) (by simpa using l)
  rw [card_singleton] at e
  omega


lemma low_pair (h : Safe u) (ne : i ≠ j) (l : lowAt u i) (r : lowAt u j) :
    (common u i j).card + (if net false u i j then 1 else 0) ≤ 1 := by
  have e := local_common h ne (Subset.refl _) (by simp [l,r])
  rw [card_pair ne] at e
  omega

lemma add_edges {V : Finset (Fin n)} (hx : x ∉ V) (a : M ⊆ V)
    (b : ∀ y ∈ M, net false u x y) :
    (u ∩ inside V).card + M.card ≤ (u ∩ inside (insert x V)).card := by
  let A := M.image (key false x)
  have dis : Disjoint (u ∩ inside V) A := by
    apply disjoint_left.mpr
    intro e he g
    obtain ⟨y,hy,rfl⟩ := mem_image.mp g
    exact hx ((key_inside (b y hy).1).mp (mem_inter.mp he).2).1
  have d : A.card = M.card := card_image_of_injective _ (key_inj _)
  rw [← d,← card_union_of_disjoint dis]
  apply card_le_card
  apply union_subset
  · exact inter_subset_inter (Subset.refl _) (inside_mono (subset_insert _ _))
  intro e he
  obtain ⟨y,hy,rfl⟩ := mem_image.mp he
  exact mem_inter.mpr ⟨(b y hy).2,(key_inside (b y hy).1).mpr
    ⟨mem_insert_self _ _,mem_insert_of_mem (a hy)⟩⟩

def Linked (u : Finset (Edge n)) (V : Finset (Fin n)) :=
  V.card ≤ (u ∩ inside V).card+1

lemma Linked.add {V : Finset (Fin n)} (h : Linked u V) (hy : y ∈ V)
    (e : net false u x y) : Linked u (insert x V) := by
  by_cases a : x ∈ V
  · rwa [insert_eq_of_mem a]
  have g := add_edges (u:=u) a (singleton_subset_iff.mpr hy) (by simpa using e)
  rw [card_singleton] at g
  unfold Linked at *
  rw [card_insert_of_notMem a]
  omega

lemma Linked.close {V : Finset (Fin n)} (h : Linked u V) (hx : x ∉ V)
    (hi : i ∈ V) (hj : j ∈ V) (ne : i ≠ j)
    (a : net false u x i) (b : net false u x j) :
    (insert x V).card ≤ (u ∩ inside (insert x V)).card := by
  have g := add_edges (u:=u) hx (M:={i,j}) (by simp [insert_subset_iff,hi,hj])
    (by simp [a,b])
  rw [card_pair ne] at g
  unfold Linked at h
  rw [card_insert_of_notMem hx]
  omega

def near (u : Finset (Edge n)) (x y : Fin n) :=
  ∃ v, net false u x v ∧ (v=y ∨ net false u v y)

lemma Linked.extend {V : Finset (Fin n)} (h : Linked u V) (hx : x ∈ V) (e : near u x y) :
    ∃ W, V ⊆ W ∧ W.card ≤ V.card+2 ∧ y ∈ W ∧ Linked u W := by
  obtain ⟨v,a,g⟩ := e
  have l := h.add hx (net_symm _ _ a)
  rcases g with rfl|b
  · exact ⟨_,subset_insert _ _,(card_insert_le _ _).trans (by omega),mem_insert_self _ _,l⟩
  exact ⟨_,(subset_insert v V).trans (subset_insert y _),by
    have := card_insert_le y (insert v V)
    have := card_insert_le v V
    omega,mem_insert_self _ _,l.add (mem_insert_self _ _) (net_symm _ _ b)⟩

lemma at_most_two {V : Finset (Fin n)}
    (h : ∀ i ∈ V, ∀ j ∈ V, ∀ k ∈ V, i ≠ j → i ≠ k → j ≠ k → False) : V.card ≤ 2 := by
  by_contra! e
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < V.card by omega)
  have t := card_erase_of_mem hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (V.erase i).card by omega)
  have g := card_erase_of_mem hj
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((V.erase i).erase j).card by omega)
  simp only [mem_erase] at hj hk
  exact h i hi j hj.2 k hk.2.2 hj.1.symm hk.2.1.symm hk.1.symm

lemma Safe.no_three (h : Safe u) {z : Fin n} (a : near u x i) (b : near u x j)
    (c : near u x z) (l : lowAt u i) (m : lowAt u j) (r : lowAt u z)
    (d : i ≠ j) (e : i ≠ z) (f : j ≠ z) : False := by
  have t : Linked u {x} := by simp [Linked]
  obtain ⟨V,v,cv,vi,hv⟩ := t.extend (mem_singleton_self _) a
  obtain ⟨W,q,cw,wj,hw⟩ := hv.extend (v (mem_singleton_self _)) b
  obtain ⟨U,s,cu,uz,hu⟩ := hw.extend (q (v (mem_singleton_self _))) c
  rw [card_singleton] at cv
  have cc : ({i,j,z} : Finset (Fin n)).card = 3 := by simp [d,e,f]
  have g := h U (by omega) {i,j,z} (by simp [insert_subset_iff,s (q vi),s wj,uz])
    cc.le (by simp [l,m,r])
  unfold Linked at hu
  omega

lemma low_neighbors (h : Safe u) (x : Fin n) :
    ((nbrs (net false u) x).filter (lowAt u)).card ≤ 2 := by
  apply at_most_two
  simp only [mem_filter,nbrs,mem_univ,true_and]
  rintro i ⟨a,l⟩ j ⟨b,m⟩ z ⟨c,r⟩
  exact h.no_three (x:=x) ⟨i,a,Or.inl rfl⟩ ⟨j,b,Or.inl rfl⟩ ⟨z,c,Or.inl rfl⟩ l m r

end RT.Short
