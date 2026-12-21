module

public import RandomThresholds.ShortDense

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}


/-- A rooted cycle records the unordered neighbor pair. In a triangle the
opposite slot repeats the root, so neither traversal is counted twice. -/
structure Frame (n : ℕ) where
  root : Fin n
  pair : Finset (Fin n)
  opp : Fin n
deriving DecidableEq

def length (sq : Bool) : ℕ := if sq then 4 else 3

def Frame.verts (a : Frame n) := insert a.root (insert a.opp a.pair)
def Frame.Valid (a : Frame n) (sq : Bool) :=
  a.pair.card = 2 ∧ a.root ∉ a.pair ∧ a.opp ∉ a.pair ∧
    (if sq then a.root ≠ a.opp else a.root = a.opp)
def Frame.On (a : Frame n) (sq : Bool) (u : Finset (Edge n)) :=
  nbrs (net false u) a.root = a.pair ∧
    (if sq then a.pair ⊆ nbrs (net false u) a.opp else CliqueOn (net false u) a.pair)

def Witness (sq : Bool) (u : Finset (Edge n)) :=
  ∃ a : Frame n, a.Valid sq ∧ a.On sq u

def Test (sq : Bool) (u : Finset (Edge n)) :=
  if sq then twoPlus false u else J false u = 0
def IsCore (sq : Bool) (u : Finset (Edge n)) :=
  if sq then Core (net false u) else Core (Comp (net false u))

variable {sq : Bool} {u : Finset (Edge n)} {a : Frame n} {f : Fin n → Fin n}

lemma valid_size (v : a.Valid sq) : a.verts.card = length sq := by
  rcases a with ⟨x,M,y⟩
  cases sq <;> simp [Frame.Valid,Frame.verts,length] at *
  · obtain ⟨c,h,_,rfl⟩ := v
    simp [c,h]
  obtain ⟨c,h,t,d⟩ := v
  simp [c,h,t,d]

lemma test_core (hn : 3 ≤ n) (h : IsCore sq u) : Test sq u := by
  cases sq
  · change Core (Comp (net false u)) at h
    rw [← net_comp] at h
    have e := graph_core_complement h
    change J false u = 0
    have v : leaves false (edges false n \ (edges false n \ u)) = leaves false u := by
      ext i
      rw [mem_leaves,mem_leaves,hits,hits]
      have eq : (edges false n \ (edges false n \ u)) ∩ star false i = u ∩ star false i := by
        ext x
        have t := @star_sub n false i
        simp only [mem_inter]
        grind
      rw [eq]
    rwa [J,v] at e
  · exact graph_core_twoPlus hn h

lemma witness_not_core (h : Witness sq u) : ¬ IsCore sq u := by
  obtain ⟨⟨x,M,z⟩,⟨c,v,t,d⟩,m,e⟩ := h
  cases sq <;> simp only [IsCore,Bool.false_eq_true,ite_false,ite_true] at *
  · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < M.card by omega)
    have ne : y ≠ x := by rintro rfl; contradiction
    have a (i) (b : Comp (net false u) y i) : Comp (net false u) x i := by
      have g : net false u x y := neigh.mp (m.symm ▸ hy)
      refine ⟨fun eq => b.2 (eq ▸ net_symm _ _ g),fun l => ?_⟩
      exact b.2 (e _ hy _ (m ▸ neigh.mpr l) b.1)
    have sym (i j) (q : Comp (net false u) i j) : Comp (net false u) j i :=
      ⟨q.1.symm,fun f => q.2 (net_symm _ _ f)⟩
    exact dominated_not_core (fun _ g => g.1 rfl) ne ⟨a,fun i g => sym _ _ (a i (sym _ _ g))⟩
  · have b (i) (g : net false u x i) : net false u z i :=
      neigh.mp (e (m ▸ neigh.mpr g))
    exact dominated_not_core net_loop d ⟨b,fun i g => net_symm _ _ (b i (net_symm _ _ g))⟩

lemma sparse_witness (h : Safe u) (t : ThinSets u) (hf : Proper (net false u) f)
    (small : Tiny (moved f)) (b : twoPlus false u) : Witness true u := by
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero (mt moved_zero.mp hf.2.2))
  let M := nbrs (net false u) x
  have s : M ⊆ fixed f := by
    intro y hy
    exact (fixed_or_moved _ _).resolve_right fun g =>
      independent_moved h t hf small hx g (b x) (b y) (neigh.mp hy)
  have d := (mem_moved.mp hx).symm
  have a := sparse_common hf.1 x
  rw [inter_eq_left.mpr s] at a
  have e := (card_le_card a).trans (low_codegree h d (moved_low h t hf.1 small hx))
  have v : M.card = 2 := le_antisymm e ((two_neighbors_net u).mpr b x)
  have q : M ⊆ nbrs (net false u) (f x) := a.trans inter_subset_right
  refine ⟨⟨x,M,f x⟩,⟨v,?_,?_,d⟩,rfl,q⟩
  · exact fun j => (neigh.mp j).1 rfl
  · exact fun j => (neigh.mp (q j)).1 rfl

lemma dense_witness (h : Safe u) (t : ThinSets u) (hf : Proper (Comp (net false u)) f)
    (small : Tiny (active f)) (b : J false u = 0) : Witness false u := by
  obtain ⟨x,hx,e,a⟩ := dense_fold h t hf small
  let M := nbrs (net false u) (f x)
  have l := target_low h t hf small (mem_image_of_mem _ hx)
  have r := local_common h e.1 (T:={f x}) (by simp) (by simpa using l)
  rw [card_singleton,ite_eq_left e] at r
  have s : M.erase x ⊆ common u (f x) x := by
    intro i hi
    obtain ⟨ne,g⟩ := mem_erase.mp hi
    exact mem_common.mpr ⟨neigh.mp g,a _ (neigh.mp g) ne⟩
  have c : M.card = 2 := by
    have v := card_le_card s
    rw [card_erase_of_mem (show x ∈ M from neigh.mpr e)] at v
    have g : 2 ≤ M.card := hits_at_least_two b e
    omega
  have d : f x ∉ M := fun j => (neigh.mp j).1 rfl
  refine ⟨⟨f x,M,f x⟩,⟨c,d,d,by simp⟩,rfl,?_⟩
  change CliqueOn (net false u) M
  intro i hi j hj ne
  by_cases g : i = x
  · subst i; exact a _ (neigh.mp hj) ne.symm
  by_cases k : j = x
  · subst j; exact net_symm _ _ (a _ (neigh.mp hi) g)
  exact False.elim (ne (card_le_one.mp (show (common u (f x) x).card ≤ 1 by omega)
    _ (s (mem_erase.mpr ⟨g,hi⟩)) _ (s (mem_erase.mpr ⟨k,hj⟩))))

end RT.Short
