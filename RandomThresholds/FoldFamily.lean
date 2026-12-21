module

public import RandomThresholds.FoldOrientation

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {R : Network (Fin n)} {f : Fin n → Fin n} {u : Finset (Edge n)}
variable {x y z w : Fin n} {i j : Edge n} {S : Finset (Edge n)}

def FoldsAlong (R : Network (Fin n)) (f : Fin n → Fin n) :=
  ∀ x, f x ≠ x → BadDigon R x (f x)

lemma FoldsAlong.pres (a : FoldsAlong R f) (loop : Loopless R) : Pres R f := by
  intro x y e
  by_cases hx : f x = x
  · rw [hx]
    by_cases hy : f y = y
    · rwa [hy]
    have b := a y hy
    have v : x ≠ f y := by
      intro h
      exact b.2.2.1 (h ▸ e)
    exact (b.2.2.2 x v (by rintro rfl; exact loop _ e)).2
  have b := a x hx
  by_cases hy : f y = y
  · rw [hy]
    have v : y ≠ f x := by
      intro h
      exact b.2.1 (h ▸ e)
    exact (b.2.2.2 y v (by rintro rfl; exact loop _ e)).1
  have c := a y hy
  have v : f y ≠ f x := by
    intro h
    rw [h] at c
    exact loop x (show R x x by rwa [← b.common_target c] at e)
  have u : f y ≠ x := by
    intro h
    rw [h] at c
    exact c.2.2.1 e
  exact (b.2.2.2 (f y) v u).1

def foldFamily (R : Network (Fin n)) (S : Finset (Edge n)) (x : Fin n) :=
  if h : ∃ i ∈ S, foldFrom R i = x then foldTo R h.choose else x

lemma foldFamily_moves (_hs : S ⊆ Zset R) (h : foldFamily R S x ≠ x) :
    ∃ i ∈ S, foldFrom R i = x ∧ foldTo R i = foldFamily R S x := by
  unfold foldFamily at *
  split
  · rename_i g
    exact ⟨_,g.choose_spec.1,g.choose_spec.2,rfl⟩
  · rename_i g
    exact (h (dite_eq_right g)).elim

lemma foldFamily_along (hs : S ⊆ Zset R) : FoldsAlong R (foldFamily R S) := by
  intro x hx
  obtain ⟨i,hi,a,b⟩ := foldFamily_moves hs hx
  rw [← b,← a]
  exact (fold_choice (hs hi)).1

lemma foldFamily_idem (hs : S ⊆ Zset R) : Idempotent (foldFamily R S) := by
  intro x
  by_cases a : foldFamily R S x = x
  · rw [a,a]
  obtain ⟨i,hi,_,b⟩ := foldFamily_moves hs a
  by_contra v
  obtain ⟨j,hj,t,_⟩ := foldFamily_moves hs v
  exact fold_separate (hs hi) (hs hj) (b.trans t.symm)

end RT
