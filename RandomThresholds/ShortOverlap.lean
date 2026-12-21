module

public import RandomThresholds.ShortCylinder

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}


variable {a d : Frame n} {sq : Bool} {u : Finset (Edge n)} {V : Finset (Fin n)}
  {x y z : Fin n}

lemma inside_two (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) (ne : y ≠ z)
    (b : net false u x y) (c : net false u x z) :
    2 ≤ hits false (u ∩ inside V) x := by
  rw [← hits_inside hx]
  have s : ({y,z} : Finset (Fin n)) ⊆ (nbrs (net false u) x ∩ V) := by
    simp [insert_subset_iff,hy,hz,neigh,b,c]
  exact (card_pair ne).symm.le.trans (card_le_card s)

lemma pair_sub (a : Frame n) : a.pair ⊆ a.verts :=
  (subset_insert _ _).trans (subset_insert _ _)

lemma on_root (v : a.Valid sq) (e : a.On sq u) : hits false u a.root = 2 := by
  rw [← nbrs_hits,e.1,v.1]

lemma on_degree (v : a.Valid sq) (e : a.On sq u) (s : a.verts ⊆ V) (hx : x ∈ a.verts) :
    2 ≤ hits false (u ∩ inside V) x := by
  have mem : a.pair ⊆ V := (pair_sub a).trans s
  have r : a.root ∈ V := s (by simp [Frame.verts])
  have o : a.opp ∈ V := s (by simp [Frame.verts])
  have g (y) (hy : y ∈ a.pair) : net false u a.root y := neigh.mp (e.1.symm ▸ hy)
  have f (y) (hy : y ∈ a.pair) : net false u a.opp y := by
    cases sq
    · rw [show a.opp = a.root from (show a.root = a.opp from v.2.2.2).symm]
      exact g y hy
    · exact neigh.mp ((show a.pair ⊆ nbrs (net false u) a.opp from e.2) hy)
  obtain ⟨i,j,d,h⟩ := card_eq_two.mp v.1
  have i₁ : i ∈ a.pair := by simp [h]
  have j₁ : j ∈ a.pair := by simp [h]
  simp only [Frame.verts,mem_insert] at hx
  rcases hx with rfl|rfl|m
  · exact inside_two r (mem i₁) (mem j₁) d (g _ i₁) (g _ j₁)
  · exact inside_two o (mem i₁) (mem j₁) d (f _ i₁) (f _ j₁)
  cases sq
  · have b : CliqueOn (net false u) a.pair := e.2
    by_cases t : x=i
    · subst x
      exact inside_two (mem m) r (mem j₁) (g _ j₁).1 (net_symm _ _ (g _ m)) (b _ m _ j₁ d)
    exact inside_two (mem m) r (mem i₁) (g _ i₁).1 (net_symm _ _ (g _ m)) (b _ m _ i₁ t)
  · exact inside_two (mem m) r o v.2.2.2 (net_symm _ _ (g _ m)) (net_symm _ _ (f _ m))

lemma on_hits (v : a.Valid sq) (e : a.On sq u) (hx : x ∈ a.verts) :
    2 ≤ hits false u x := by
  apply (on_degree v e (Subset.refl _) hx).trans
  exact card_le_card (inter_subset_inter inter_subset_left (Subset.refl _))

lemma same_root (v : a.Valid sq) (e : a.On sq u) (w : d.Valid sq) (f : d.On sq u)
    (ne : a ≠ d) (b : a.root = d.root) :
    (a.verts ∪ d.verts).card + 1 ≤ (u ∩ inside (a.verts ∪ d.verts)).card := by
  have t : a.pair = d.pair := by rw [← e.1,← f.1,b]
  have j : a.opp ≠ d.opp := by
    intro g
    apply ne
    cases a; cases d; simp_all
  cases sq
  · exact (j ((show a.root = a.opp from v.2.2.2).symm.trans
      (b.trans (show d.root = d.opp from w.2.2.2)))).elim
  have l : a.root ≠ a.opp := v.2.2.2
  have m : a.root ≠ d.opp := b ▸ (show d.root ≠ d.opp from w.2.2.2)
  let W : Finset (Fin n) := {a.root,a.opp,d.opp}
  have c : W.card = 3 := by simp [W,l,m,j]
  have s (y) (hy : y ∈ a.pair) : W ⊆ nbrs (net false u) y := by
    have h₁ := net_symm _ _ (neigh.mp (e.1.symm ▸ hy))
    have h₂ := net_symm _ _ (neigh.mp ((show a.pair ⊆ nbrs (net false u) a.opp from e.2) hy))
    have h₃ := net_symm _ _ (neigh.mp ((show d.pair ⊆ nbrs (net false u) d.opp from f.2) (t ▸ hy)))
    simp [W,insert_subset_iff,neigh,h₁,h₂,h₃]
  obtain ⟨x,y,dxy,r⟩ := card_eq_two.mp v.1
  have q : W ⊆ common u x y := subset_inter (s x (by simp [r])) (s y (by simp [r]))
  have g := double_star dxy q
  have eq : a.verts ∪ d.verts = insert x (insert y W) := by
    ext i
    simp only [Frame.verts,mem_union,mem_insert,← b,← t,r,W,mem_singleton]
    tauto
  rw [eq]
  have := card_insert_le x (insert y W)
  have := card_insert_le y W
  omega

lemma overlap_pattern (v : a.Valid sq) (e : a.On sq u) (w : d.Valid sq) (f : d.On sq u)
    (ne : a ≠ d) : pattern (a.verts ∪ d.verts) {a.root,d.root} u := by
  have l : lowAt u a.root := by rw [lowAt,on_root v e];decide
  have r : lowAt u d.root := by rw [lowAt,on_root w f];decide
  refine ⟨(card_insert_le _ _).trans (by simp),by simp [l,r],?_⟩
  by_cases b : a.root = d.root
  · have c : ({a.root,d.root} : Finset (Fin n)).card = 1 := by simp [b]
    have := same_root v e w f ne b
    omega
  rw [card_pair b]
  let V := a.verts ∪ d.verts
  have g : 2*V.card ≤ 2*(u ∩ inside V).card := by
    apply le_trans _ (hits_sum _ V)
    calc
      _ = ∑ _x ∈ V, 2 := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        rcases mem_union.mp hi with h|h
        · exact on_degree v e subset_union_left h
        · exact on_degree w f subset_union_right h
  unfold V at g
  omega

end RT.Short
