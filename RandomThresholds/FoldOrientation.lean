module

public import RandomThresholds.FoldKeys

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {R : Network (Fin n)} {f : Fin n → Fin n} {u : Finset (Edge n)}
variable {x y z w : Fin n} {i j : Edge n} {S : Finset (Edge n)}

lemma BadDigon.only_hole (a : BadDigon R x y) (b : Hole R y z) : z = x := by
  by_contra h
  exact b.2.1 (a.2.2.2 z b.1.symm h).1

lemma BadDigon.hole (a : BadDigon R x y) : Hole R x y := ⟨a.1,a.2.1,a.2.2.1⟩

lemma BadDigon.common_target (a : BadDigon R x y) (b : BadDigon R z y) : x = z :=
  b.only_hole ⟨a.1.symm,a.2.2.1,a.2.1⟩

def foldFrom (R : Network (Fin n)) (i : Edge n) :=
  if BadDigon R i.1 i.2 then i.1 else i.2

def foldTo (R : Network (Fin n)) (i : Edge n) :=
  if BadDigon R i.1 i.2 then i.2 else i.1

lemma fold_choice (h : i ∈ Zset R) :
    BadDigon R (foldFrom R i) (foldTo R i) ∧ key false (foldFrom R i) (foldTo R i) = i := by
  obtain ⟨a,b⟩ := mem_filter.mp h
  have e : i.1 < i.2 := by simpa [edges] using a
  unfold foldFrom foldTo
  split
  · rename_i v
    exact ⟨v,by simp [key,e.le]⟩
  · rename_i v
    exact ⟨b.resolve_left v,by rw [graph_key_swap];simp [key,e.le]⟩

lemma RetractionSystem.distinct_sources (o : RetractionSystem R) :
    Set.InjOn (foldFrom R) (Zset R : Set (Edge n)) := by
  intro i hi j hj eq
  obtain ⟨a,b⟩ := fold_choice hi
  obtain ⟨v,w⟩ := fold_choice hj
  rw [eq] at a b
  rw [o.unique a v,w] at b
  exact b.symm

lemma fold_separate (hi : i ∈ Zset R) (hj : j ∈ Zset R) : foldTo R i ≠ foldFrom R j := by
  obtain ⟨a,b⟩ := fold_choice hi
  obtain ⟨v,w⟩ := fold_choice hj
  intro e
  rw [← e] at v w
  rw [a.only_hole v.hole,graph_key_swap,b] at w
  subst j
  exact a.1 e.symm

end RT
