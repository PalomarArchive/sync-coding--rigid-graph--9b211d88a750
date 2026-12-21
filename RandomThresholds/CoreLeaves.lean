module

public import RandomThresholds.UniformLeaves

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {u : Finset (Edge n)} {i j : Fin n}

lemma third_vertex (hn : 3 ≤ n) (i j : Fin n) : ∃ z, z ≠ i ∧ z ≠ j := by
  by_contra! h
  have e : univ ⊆ ({i,j} : Finset (Fin n)) := by
    intro z _
    simp only [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr (h z)
  have a := card_le_card e
  have b := card_insert_le i ({j} : Finset (Fin n))
  rw [card_univ,Fintype.card_fin] at a
  rw [card_singleton] at b
  omega

lemma core_no_iso {R : Network (Fin n)} (hn : 2 ≤ n) (loop : Loopless R) (hc : Core R)
    (i : Fin n) : ¬ Isolate R i := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  by_cases e : i = a
  · subst i
    exact fun h => iso_not_core loop (show a ≠ b from by simp [a,b]) h hc
  · exact fun h => iso_not_core loop e h hc

lemma graph_core_no_leaf {R : Network (Fin n)} (hn : 3 ≤ n) (loop : Loopless R)
    (sym : ∀ x y, R x y → R y x) (hc : Core R) : ¬ LeafAt R i j := by
  intro h
  have ij : i ≠ j := fun e => loop j (e ▸ h.1)
  have g : LeafAt R j i := by
    refine ⟨sym _ _ h.1,fun x hx => ?_⟩
    by_contra ne
    exact leaf_fold loop sym h x (Ne.symm ne) hx hc
  obtain ⟨z,zi,zj⟩ := third_vertex hn i j
  have ex : ∃ w, R z w := by
    by_contra! a
    exact core_no_iso (by omega) loop hc z (fun w => ⟨a w,fun e => a w (sym _ _ e)⟩)
  obtain ⟨w,hw⟩ := ex
  let f := fun v => if v = i then z else if v = j then w else v
  have hf : Pres R f := by
    intro x y e
    by_cases xi : x = i
    · subst x
      rw [h.2 y e]
      simpa [f,ij.symm] using hw
    by_cases xj : x = j
    · subst x
      rw [g.2 y e]
      simpa [f,ij.symm] using sym _ _ hw
    have yi : y ≠ i := by rintro rfl; exact xj (h.2 x (sym _ _ e))
    have yj : y ≠ j := by rintro rfl; exact xi (g.2 x (sym _ _ e))
    simpa [f,xi,xj,yi,yj] using e
  exact zi (hc f hf (by simp [f,zi,zj]))

lemma key_star (h : i ≠ j) : key false i j ∈ star false i := by
  refine mem_filter.mpr ⟨key_mem false h,?_⟩
  rcases le_total i j with he|he
  · exact Or.inl (by simp [key,he])
  · exact Or.inr (by simp [key,he])

lemma graph_hit_leaf (h : hits false u i = 1) : ∃ j, LeafAt (net false u) i j := by
  obtain ⟨⟨a,b⟩,eq⟩ := card_eq_one.mp h
  have e : (a,b) ∈ u ∩ star false i := by rw [eq]; simp
  obtain ⟨hu,hk⟩ := mem_inter.mp e
  obtain ⟨he,hi⟩ := mem_filter.mp hk
  have lt : a < b := by simpa [edges] using he
  have ex : ∃ j, net false u i j := by
    change a = i ∨ b = i at hi
    have ab : net false u a b := ⟨lt.ne,by simpa [key,lt.le] using hu⟩
    rcases hi with rfl|rfl
    · exact ⟨b,ab⟩
    · exact ⟨a,net_symm _ _ ab⟩
  obtain ⟨j,hj⟩ := ex
  have uni (k) (e : net false u i k) : key false i k = (a,b) :=
    mem_singleton.mp (eq ▸ (show key false i k ∈ u ∩ star false i from
      mem_inter.mpr ⟨e.2,key_star e.1⟩))
  exact ⟨j,hj,fun k e => by
    by_contra ne
    exact key_ne ne ((uni j hj).trans (uni k e).symm)⟩

lemma core_hits_pos {d : Bool} (hn : 2 ≤ n) (hc : Core (net d u)) (i : Fin n) :
    0 < hits d u i := by
  exact Nat.pos_of_ne_zero fun h => core_no_iso hn net_loop hc i
    ((iso_iff i).mp (hits_zero.mp h))

theorem graph_core_twoPlus (hn : 3 ≤ n) (hc : Core (net false u)) : twoPlus false u := by
  intro i
  have pos := core_hits_pos (by omega) hc i
  by_contra! small
  obtain ⟨j,h⟩ := graph_hit_leaf (show hits false u i = 1 by omega)
  exact graph_core_no_leaf hn net_loop net_symm hc h

theorem graph_core_complement (hc : Core (net false u)) :
    J false (edges false n \ u) = 0 := by
  rw [J,card_eq_zero,eq_empty_iff_forall_notMem]
  intro i hi
  obtain ⟨j,h⟩ := graph_hit_leaf (mem_leaves.mp hi)
  rw [net_comp] at h
  exact complement_leaf net_loop net_symm h hc
end RT
