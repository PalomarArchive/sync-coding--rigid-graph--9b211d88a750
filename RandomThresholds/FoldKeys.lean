module

public import RandomThresholds.RetractionSystem

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {R : Network (Fin n)} {f : Fin n → Fin n} {u : Finset (Edge n)}
variable {x y z w : Fin n} {i j : Edge n} {S : Finset (Edge n)}

lemma graph_key_swap (x y : Fin n) : key false x y = key false y x := by
  simp [key,min_comm,max_comm]

lemma graph_key_cases (h : key false x y = key false z w) :
    x = z ∧ y = w ∨ x = w ∧ y = z := by
  simp [key,min_def,max_def] at h
  grind

lemma BadDigon.key_mem_Z (a : BadDigon R x y) : key false x y ∈ Zset R := by
  refine mem_filter.mpr ⟨key_mem false a.1,?_⟩
  rcases le_total x y with h|h
  · exact Or.inl (by simpa [key,h] using a)
  · exact Or.inr (by simpa [key,h] using a)

def foldKeys (f : Fin n → Fin n) :=
  (moved f).image fun x => key false x (f x)

lemma foldKeys_card (h : Idempotent f) : (foldKeys f).card = (moved f).card := by
  apply card_image_of_injOn
  intro x hx y hy e
  rcases graph_key_cases e with t|t
  · exact t.1
  exfalso
  apply mem_moved.mp hx
  rw [t.1,h y]

lemma RetractionSystem.keys (o : RetractionSystem R) (a : Pres R f) (h : Idempotent f) :
    foldKeys f ⊆ Zset R := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  have ne := mem_moved.mp hx
  have t : f ≠ id := fun e => ne (congrFun e x)
  exact (o.forced f ⟨a,h,t⟩ x ne.symm).key_mem_Z

lemma RetractionSystem.max_moved (o : RetractionSystem R) (a : Pres R f) (h : Idempotent f) :
    (moved f).card ≤ Z R := by
  rw [← foldKeys_card h]
  exact card_le_card (o.keys a h)

end RT
