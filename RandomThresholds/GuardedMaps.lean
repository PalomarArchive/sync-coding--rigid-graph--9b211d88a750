module

public import RandomThresholds.GuardedFaults

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {R : Network (Fin n)} {x y z w : Fin n} {u : Finset (Edge n)}

lemma proper_hole {f : Fin n → Fin n} (loop : Loopless R) (hf : Proper R f) (h : x ≠ f x) :
    Hole R x (f x) := by
  refine ⟨h,?_,?_⟩ <;> intro a <;> have g := hf.1 a <;>
    rw [hf.2.1 x] at g <;> exact loop _ g

lemma proper_guard {f : Fin n → Fin n} (loop : Loopless R) (hf : Proper R f) (x : Fin n) :
    Guard R x (f x) := by
  intro v _ _ a b
  have e : v ≠ f v := by
    intro eq
    apply b
    simpa only [← eq] using hf.1 a
  exact ⟨_,proper_hole loop hf e⟩

lemma guard_fixed (h : ¬guardedFaults u) (g : Guard (net true u) x y)
    (a : Hole (net true u) x y) (zx : z ≠ x) (zy : z ≠ y) :
    (net true u x z ∨ net true u y z) ∧ (net true u z x ∨ net true u z y) := by
  obtain ⟨xy,b,c⟩ := a
  have l := absent b xy
  have r := absent c xy.symm
  constructor
  · by_contra! e
    have d := absent e.1 zx.symm
    have f := absent e.2 zy.symm
    apply h
    refine Or.inl (Or.inr ⟨(x,y,z),?_⟩)
    simp [guardedPattern,outgoing,edges,insert_subset_iff,card_insert_of_notMem,g,
      xy,xy.symm,zx,zx.symm,zy,zy.symm,disjoint_left]
    grind
  · by_contra! e
    have d := absent e.1 zx
    have f := absent e.2 zy
    apply h
    refine Or.inr (Or.inl ⟨(x,y,z),?_⟩)
    simp [guardedPattern,incoming,edges,insert_subset_iff,card_insert_of_notMem,g,
      xy,xy.symm,zx,zx.symm,zy,zy.symm,disjoint_left]
    grind

lemma guard_moved (h : ¬guardedFaults u) (g : Guard (net true u) x y)
    (a : Hole (net true u) x y) (b : Hole (net true u) z w)
    (zx : z ≠ x) (zy : z ≠ y) (xw : x ≠ w) :
    net true u y z ∧ net true u z y := by
  obtain ⟨xy,c,d⟩ := a
  obtain ⟨zw,e,f⟩ := b
  have l := absent c xy
  have r := absent d xy.symm
  have s := absent e zw
  have t := absent f zw.symm
  have yw : y ≠ w := by
    intro eq
    subst w
    apply h
    refine Or.inl (Or.inl ⟨(x,y,z),?_⟩)
    simp [guardedPattern,shared,edges,insert_subset_iff,card_insert_of_notMem,g,
      xy,xy.symm,zx,zx.symm,zy,zy.symm,disjoint_left]
    grind
  constructor
  · by_contra a
    have v := absent a zy.symm
    apply h
    refine Or.inr (Or.inr (Or.inl ⟨(x,y,z,w),?_⟩))
    simp [guardedPattern,crossArc,edges,insert_subset_iff,card_insert_of_notMem,g,
      xy,xy.symm,zx,zx.symm,zy,zy.symm,xw,xw.symm,yw,yw.symm,zw,zw.symm,disjoint_left]
    grind
  · by_contra a
    have v := absent a zy
    apply h
    refine Or.inr (Or.inr (Or.inr ⟨(x,y,z,w),?_⟩))
    simp [guardedPattern,crossReverse,edges,insert_subset_iff,card_insert_of_notMem,g,
      xy,xy.symm,zx,zx.symm,zy,zy.symm,xw,xw.symm,yw,yw.symm,zw,zw.symm,disjoint_left]
    grind

theorem guard_core_iff (h : ¬guardedFaults u) : Core (net true u) ↔ NoBad (net true u) := by
  refine ⟨fun c => noFold_noBad net_loop (core_noFold net_loop c),fun g => ?_⟩
  rw [core_iff_no_retraction]
  rintro ⟨f,hf⟩
  obtain ⟨a,ha⟩ : ∃ a, a ≠ f a := by
    by_contra! bad
    exact hf.2.2 (funext fun x => (bad x).symm)
  have e := proper_hole net_loop hf ha
  have r := proper_guard net_loop hf a
  apply g
  refine ⟨a,f a,ha,e.2.1,e.2.2,?_⟩
  intro z zb za
  by_cases hz : z = f z
  · have l := guard_fixed h r e za zb
    exact ⟨l.1.elim (fun v => by simpa only [← hz] using hf.1 v) id,
      l.2.elim (fun v => by simpa only [← hz] using hf.1 v) id⟩
  · have az : a ≠ f z := by
      intro eq
      apply ha
      rw [eq,hf.2.1 z]
    exact guard_moved h r e (proper_hole net_loop hf hz) za zb az

theorem guarded_digon_error (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |law true n p Core - law true n p NoBad| ≤
      (3*(n:ℝ)^3*(1-p)^4 + 2*(n:ℝ)^4*(1-p)^5)*guardFactor n (1-p) :=
  (event_difference hp _ _ _ (fun _ => guard_core_iff)).trans (guarded_fault_bound hn hp)
end RT
