module

public import RandomThresholds.GraphDistancePeak

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {R : Network (Fin n)} {f : Fin n → Fin n} {u : Finset (Edge n)}
variable {x y z w : Fin n} {i j : Edge n} {S : Finset (Edge n)}

/-- Every moved vertex must fold along a bad digon. Distinct bad digons
with a common source must have the same target. -/
structure RetractionSystem (R : Network (Fin n)) : Prop where
  forced : ∀ f, Proper R f → ∀ a, a ≠ f a → BadDigon R a (f a)
  unique : ∀ ⦃x y z⦄, BadDigon R x y → BadDigon R x z → y = z

lemma Core.system (c : Core R) (l : Loopless R) : RetractionSystem R where
  forced f h := ((core_iff_no_retraction.mp c) ⟨f,h⟩).elim
  unique _ _ _ a := (digon_fold l a c).elim

lemma guarded_fold (h : ¬guardedFaults u) (hf : Proper (net true u) f)
    {a : Fin n} (ha : a ≠ f a) : BadDigon (net true u) a (f a) := by
  have e := proper_hole net_loop hf ha
  have r := proper_guard net_loop hf a
  refine ⟨ha,e.2.1,e.2.2,?_⟩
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

def sharedSource : Triple n → Finset (Edge n)
  | (a,b,c) => {(a,b),(b,a),(a,c),(c,a)}

lemma fold_unique (h : ¬tripleFault sharedSource u)
    (a : BadDigon (net true u) x y) (b : BadDigon (net true u) x z) : y = z := by
  obtain ⟨xy,v,w,t⟩ := a
  obtain ⟨xz,s,r,_⟩ := b
  have g : Guard (net true u) x y := fun c cx cy _ e => (e (t c cy cx).1).elim
  have l := absent v xy
  have k := absent w xy.symm
  have j := absent s xz
  have m := absent r xz.symm
  by_contra yz
  change y ≠ z at yz
  apply h
  refine ⟨(x,y,z),?_⟩
  simp [guardedPattern,sharedSource,edges,insert_subset_iff,card_insert_of_notMem,g,
    xy,xy.symm,xz,xz.symm,yz,yz.symm,disjoint_left]
  grind

lemma guarded_system (h : ¬guardedFaults u) (g : ¬tripleFault sharedSource u) :
    RetractionSystem (net true u) :=
  ⟨fun _ hf _ ha => guarded_fold h hf ha,fun _ _ _ => fold_unique g⟩

end RT
