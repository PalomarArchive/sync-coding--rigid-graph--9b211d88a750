module

public import RandomThresholds.Covariance

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {u : Finset (Edge n)} {i j : Fin n}
  {V : Type*} {R : Network V} {x y : V}

def NoFold (R : Network V) := ∀ ⦃x y⦄, x ≠ y → ¬ Dominates R x y

def SingleRetraction (R : Network (Fin n)) :=
  ∃ f, Proper R f ∧ (moved f).card = 1

lemma core_noFold (loop : Loopless R) (h : Core R) : NoFold R :=
  fun _ _ ne g => dominated_not_core loop ne g h

lemma single_of_not_noFold {R : Network (Fin n)} (loop : Loopless R) (a : ¬NoFold R) :
    SingleRetraction R := by
  unfold NoFold at a
  push Not at a
  obtain ⟨x,y,ne,h⟩ := a
  let g (z : Fin n) := if z = x then y else z
  have hg : Pres R g := by
    intro a b e
    by_cases ha : a = x
    · subst a
      have hb : b ≠ x := fun eq => loop x (eq ▸ e)
      simpa [g,hb] using h.1 b e
    · by_cases hb : b = x
      · subst b; simpa [g,ha] using h.2 a e
      · simpa [g,ha,hb]

  have hi : Idempotent g := by
    intro z
    by_cases e : z = x <;> simp [g,e]
  have eq : moved g = {x} := by
    ext z
    by_cases e : z = x <;> simp [mem_moved,g,e,ne.symm]
  exact ⟨g,⟨hg,hi,fun e => ne (by simpa [g] using (congrFun e x).symm)⟩,by rw [eq,card_singleton]⟩

lemma noFold_iso {R : Network (Fin n)} (hn : 2 ≤ n) (hc : NoFold R) (i : Fin n) :
    ¬ Isolate R i := by
  intro h
  have a (j : Fin n) (ne : i ≠ j) : False :=
    hc ne ⟨fun z e => ((h z).1 e).elim, fun z e => ((h z).2 e).elim⟩
  by_cases e : i.val = 0
  · exact a ⟨1,by omega⟩ (by intro he; have := congrArg Fin.val he; simp [e] at this)
  · exact a ⟨0,by omega⟩ (fun h => e (congrArg Fin.val h))

lemma noFold_hits {d : Bool} (hn : 2 ≤ n) (hc : NoFold (net d u)) (i : Fin n) :
    0 < hits d u i :=
  Nat.pos_of_ne_zero fun h => noFold_iso hn hc i ((iso_iff i).mp (hits_zero.mp h))

lemma noFold_noBad {R : Network (Fin n)} (loop : Loopless R) (h : NoFold R) : NoBad R := by
  rintro ⟨x,y,ne,n1,n2,rest⟩
  apply h ne
  constructor
  · intro z e
    exact (rest z (fun h => n1 (h ▸ e)) (fun h => loop x (h ▸ e))).1
  · intro z e
    exact (rest z (fun h => n2 (h ▸ e)) (fun h => loop x (h ▸ e))).2

lemma noFold_complement_leaf (hc : NoFold (net false u)) (h : LeafAt (Comp (net false u)) i j) :
    False := by
  apply noFold_noBad net_loop hc
  refine ⟨j,i,h.1.1.symm,fun e => h.1.2 (net_symm _ _ e),h.1.2,?_⟩
  intro z zi zj
  have e : net false u i z := by
    by_contra hn
    exact zj (h.2 _ ⟨zi.symm,hn⟩)
  exact ⟨e,net_symm _ _ e⟩

lemma noFold_complement (hc : NoFold (net false u)) : J false (edges false n \ u) = 0 := by
  rw [J,card_eq_zero,eq_empty_iff_forall_notMem]
  intro i hi
  obtain ⟨j,h⟩ := graph_hit_leaf (mem_leaves.mp hi)
  rw [net_comp] at h
  exact noFold_complement_leaf hc h

lemma noFold_local (hn : 2 ≤ n) (hc : NoFold (net false u)) (h : LocallySparse u) :
    twoPlus false u := by
  intro x
  have e := noFold_hits hn hc x
  by_contra! g
  obtain ⟨y,l⟩ := graph_hit_leaf (show hits false u x = 1 by omega)
  have a : nbrs (net false u) y ⊆ {x} := by
    intro z hz
    have b := (mem_filter.mp hz).2
    rw [mem_singleton]
    by_contra ne
    have d (v : Fin n) (e : net false u x v) : net false u z v := by
      rw [l.2 _ e]
      exact net_symm _ _ b
    exact hc (Ne.symm ne) ⟨d,fun v t => net_symm _ _ (d v (net_symm _ _ t))⟩
  have b : lowAt u y := by
    rw [lowAt,← nbrs_hits]
    exact (card_le_card a).trans (by simp)
  exact (low_apart h l.1.1 (show lowAt u x from by unfold lowAt;omega) b).1 l.1
end RT
