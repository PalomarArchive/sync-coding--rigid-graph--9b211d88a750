module

public import RandomThresholds.FoldFamily

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {R : Network (Fin n)} {f : Fin n → Fin n} {u : Finset (Edge n)}
variable {x y z w : Fin n} {i j : Edge n} {S : Finset (Edge n)}

lemma RetractionSystem.move_from (o : RetractionSystem R)
    (hs : S ⊆ Zset R) (hi : i ∈ S) : foldFamily R S (foldFrom R i) = foldTo R i := by
  have h : ∃ j ∈ S, foldFrom R j = foldFrom R i := ⟨i,hi,rfl⟩
  rw [foldFamily,dite_eq_left h,o.distinct_sources (hs h.choose_spec.1) (hs hi) h.choose_spec.2]

theorem RetractionSystem.fold_keys (o : RetractionSystem R) (hs : S ⊆ Zset R) :
    foldKeys (foldFamily R S) = S := by
  apply Subset.antisymm
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hj,a,b⟩ := foldFamily_moves hs (mem_moved.mp hx)
    rw [← b,← a,(fold_choice (hs hj)).2]
    exact hj
  intro i hi
  obtain ⟨a,b⟩ := fold_choice (hs hi)
  refine mem_image.mpr ⟨foldFrom R i,mem_moved.mpr ?_,?_⟩
  · rw [o.move_from hs hi]
    exact a.1.symm
  · rw [o.move_from hs hi]
    exact b

def RetractMap (R : Network (Fin n)) (f : Fin n → Fin n) := Pres R f ∧ Idempotent f

theorem RetractionSystem.support_iff (o : RetractionSystem R) (loop : Loopless R) :
    (∃ f, RetractMap R f ∧ foldKeys f = S) ↔ S ⊆ Zset R := by
  constructor
  · rintro ⟨f,⟨a,b⟩,rfl⟩
    exact o.keys a b
  · intro hs
    exact ⟨foldFamily R S,⟨(foldFamily_along hs).pres loop,foldFamily_idem hs⟩,o.fold_keys hs⟩

theorem RetractionSystem.moved_iff (o : RetractionSystem R) (loop : Loopless R) (k : ℕ) :
    (∃ f, RetractMap R f ∧ (moved f).card = k) ↔ k ≤ Z R := by
  constructor
  · rintro ⟨f,⟨a,b⟩,rfl⟩
    exact o.max_moved a b
  intro h
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (s:=Zset R) h
  obtain ⟨f,hf,e⟩ := (o.support_iff loop).mpr hs
  exact ⟨f,hf,by rw [← foldKeys_card hf.2,e,hc]⟩

end RT
