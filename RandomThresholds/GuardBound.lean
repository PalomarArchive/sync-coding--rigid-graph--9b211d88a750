module

public import RandomThresholds.GuardCost

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {x y : Fin n} {V : Finset (Fin n)} {M u : Finset (Edge n)}

def repeatOut (x y z : Fin n) : Finset (Edge n) := {(y,z),(x,z)}
def returnArc (y z : Fin n) : Finset (Edge n) := {(y,z),(z,y)}
def outsideHole (y : Fin n) (zw : Fin n × Fin n) : Finset (Edge n) :=
  {(y,zw.1),(zw.1,zw.2),(zw.2,zw.1)}

lemma guard_cover (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y)
    (sub : M ⊆ V ×ˢ V) (h : Guard (net true u) x y) (e : Disjoint u M) :
    (exits y V ⊆ u ∧ Disjoint u M) ∨
    (∃ z, extraMiss M 2 (repeatOut x y z) u) ∨
    (∃ z, extraMiss M 2 (returnArc y z) u) ∨
    (∃ zw, extraMiss M 3 (outsideHole y zw) u) := by
  by_cases g : exits y V ⊆ u
  · exact Or.inl ⟨g,e⟩
  right
  obtain ⟨a,ha,hne⟩ := not_subset.mp g
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  have out := (mem_sdiff.mp hz).2
  have zx : z ≠ x := fun c => out (c.symm ▸ hx)
  have zy : z ≠ y := fun c => out (c.symm ▸ hy)
  have f (w : Fin n) : (w,z) ∉ M := fun a => out (mem_product.mp (sub a)).2
  have b (w : Fin n) : (z,w) ∉ M := fun a => out (mem_product.mp (sub a)).1
  by_cases az : (x,z) ∈ u
  · right
    obtain ⟨w,zw,c,d⟩ := h z zx zy ⟨zx.symm,az⟩ (fun a => hne a.2)
    have l := absent c zw
    have r := absent d zw.symm
    by_cases wy : w = y
    · subst w
      exact Or.inl ⟨z,by simp [extraMiss,returnArc,edges,zy,zy.symm,
        insert_subset_iff,e,disjoint_insert_left,disjoint_insert_right,f,b,hne,l]⟩
    · refine Or.inr ⟨(z,w),?_⟩
      simp [extraMiss,outsideHole,card_insert_of_notMem,edges,zy.symm,zw,zw.symm,Ne.symm wy,
        insert_subset_iff,e,disjoint_insert_left,disjoint_insert_right,f,b,hne,l,r]
  · refine Or.inl ⟨z,?_⟩
    simp [extraMiss,repeatOut,edges,zx.symm,zy.symm,ne.symm,
      insert_subset_iff,e,disjoint_insert_left,disjoint_insert_right,f,hne,az]

theorem guard_bound (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y) (hv : V.card ≤ 4)
    (hm : M ⊆ edges true n) (sub : M ⊆ V ×ˢ V) :
    prob (edges true n) p (fun u => Guard (net true u) x y ∧ Disjoint u M) ≤
      (1-p)^M.card * guardFactor n (1-p) := by
  apply le_trans (prob_mono _ _ hp (fun _ _ h => guard_cover hx hy ne sub h.1 h.2))
  apply (prob_or_le _ hp _ _).trans
  apply le_trans (add_le_add (exits_bound hn hp hv hy hm) (prob_or_le _ hp _ _))
  apply le_trans (add_le_add (le_refl _) (add_le_add
    (extra_cost hp hm (repeatOut x y) 2) ((prob_or_le _ hp _ _).trans (add_le_add
      (extra_cost hp hm (returnArc y) 2) (extra_cost hp hm (outsideHole y) 3)))))
  simp only [Fintype.card_fin,Fintype.card_prod,Nat.cast_mul,pow_add,guardFactor]
  exact le_of_eq (by ring)
end RT
