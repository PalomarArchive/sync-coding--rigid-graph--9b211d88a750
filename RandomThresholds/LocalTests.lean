module

public import RandomThresholds.UnderlyingAgreement

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {R : Network (Fin n)} {i j : Fin n}

/-- The missing incidences at i have a single other endpoint j,
and both directions are missing. -/
lemma bad_digon_singleton :
    BadDigon R j i ↔ j ∈ nbrs (Mutual (Comp R)) i ∧ nbrs (Under (Comp R)) i = {j} := by
  simp only [nbrs,mem_filter,mem_univ,true_and,Mutual,Comp,Under]
  constructor
  · rintro ⟨ne,a,b,h⟩
    refine ⟨⟨⟨ne.symm,b⟩,ne,a⟩,?_⟩
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro (⟨e,f⟩|⟨e,f⟩)
      · exact by_contra fun g => f (h x e.symm g).1
      · exact by_contra fun g => f (h x e g).2
    · rintro rfl
      exact Or.inl ⟨ne.symm,b⟩
  · rintro ⟨⟨⟨_,b⟩,ne,a⟩,e⟩
    refine ⟨ne,a,b,?_⟩
    intro x h g
    have q := mt (fun h => mem_singleton.mp (e ▸ h : x ∈ ({j} : Finset (Fin n)))) g
    simp only [mem_filter,mem_univ,true_and] at q
    exact ⟨by_contra fun f => q (Or.inl ⟨h.symm,f⟩),by_contra fun f => q (Or.inr ⟨h,f⟩)⟩

lemma mutual_neighbor_subset (R : Network (Fin n)) (i : Fin n) :
    nbrs (Mutual R) i ⊆ nbrs (Under R) i := by
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp hj).2.1⟩

/-- A test for Z = 0 using two degree counts for each vertex. -/
theorem no_bad_degree (R : Network (Fin n)) :
    NoBad R ↔ ∀ i, (nbrs (Under (Comp R)) i).card = 1 →
      (nbrs (Mutual (Comp R)) i).card = 0 := by
  constructor
  · intro h i he
    obtain ⟨j,e⟩ := card_eq_one.mp he
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    have g := mutual_neighbor_subset (Comp R) i hk
    rw [e,mem_singleton] at g
    subst k
    exact h ⟨j,i,bad_digon_singleton.mpr ⟨hk,e⟩⟩
  · rintro h ⟨j,i,b⟩
    obtain ⟨a,c⟩ := bad_digon_singleton.mp b
    have f := h i (card_eq_one.mpr ⟨j,c⟩)
    exact (card_pos.mpr ⟨j,a⟩).ne' f

lemma under_graph (u : Finset (Edge n)) : Under (net false u) = net false u := by
  funext i j
  exact propext ⟨fun h => h.elim id (net_symm _ _),Or.inl⟩

lemma mutual_graph (u : Finset (Edge n)) : Mutual (net false u) = net false u := by
  funext i j
  exact propext ⟨fun h => h.1,fun h => ⟨h,net_symm _ _ h⟩⟩

theorem no_bad_graph (u : Finset (Edge n)) :
    NoBad (net false u) ↔ J false (edges false n \ u) = 0 := by
  rw [no_bad_degree,← net_comp,under_graph,mutual_graph]
  simp only [nbrs_hits,J,leaves,card_eq_zero,eq_empty_iff_forall_notMem,
    mem_filter,mem_univ,true_and]
  constructor
  · intro h i hi
    have e := h i hi
    omega
  · exact fun h i hi => (h i hi).elim

/-- The same predicate is used in both models. -/
def LocalCore (R : Network (Fin n)) := TwoNeighbors (Under R) ∧ NoBad R
def LocalAsym (R : Network (Fin n)) := FewIsolates R ∧ FewIsolates (Comp R)
def LocalRigid (R : Network (Fin n)) := LocalCore R ∧ LocalAsym R

lemma local_core_graph (u : Finset (Edge n)) :
    LocalCore (net false u) ↔ GraphNecessary u := by
  rw [LocalCore,under_graph,two_neighbors_net,no_bad_graph]
  rfl
end RT
