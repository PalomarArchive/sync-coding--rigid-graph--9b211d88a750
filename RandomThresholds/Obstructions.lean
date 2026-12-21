module

public import RandomThresholds.Structures

@[expose] public section

namespace RT
open Function
variable {V : Type*} {R : Network V} {x y : V}

def Isolate (R : Network V) (x : V) := ∀ y, ¬ R x y ∧ ¬ R y x
def FewIsolates (R : Network V) := ∀ x y, Isolate R x → Isolate R y → x = y
def LeafAt (R : Network V) (x y : V) := R x y ∧ ∀ z, R x z → z = y
def Dominates (R : Network V) (x y : V) :=
  (∀ z, R x z → R y z) ∧ (∀ z, R z x → R z y)

theorem dominated_not_core (loop : Loopless R) (ne : x ≠ y) (h : Dominates R x y) :
    ¬ Core R := by
  classical
  let g (z : V) := if z = x then y else z
  have hg : Pres R g := by
    intro a b e
    by_cases ha : a = x
    · subst a
      have hb : b ≠ x := fun eq => loop x (eq ▸ e)
      simpa [g,hb] using h.1 b e
    · by_cases hb : b = x
      · subst b; simpa [g,ha] using h.2 a e
      · simpa [g,ha,hb]
  exact fun c => ne (c g hg (by simp [g]))

theorem iso_not_core (loop : Loopless R) (ne : x ≠ y) (h : Isolate R x) : ¬ Core R :=
  dominated_not_core loop ne ⟨fun z e => ((h z).1 e).elim, fun z e => ((h z).2 e).elim⟩

theorem asym_few (h : Asym R) : FewIsolates R := by
  classical
  intro a b ha hb
  let g := Equiv.swap a b
  have pres : Pres R g := by
    intro u v e
    have ua : u ≠ a := fun eq => (ha v).1 (eq ▸ e)
    have ub : u ≠ b := fun eq => (hb v).1 (eq ▸ e)
    have va : v ≠ a := fun eq => (ha u).2 (eq ▸ e)
    have vb : v ≠ b := fun eq => (hb u).2 (eq ▸ e)
    simpa only [g, Equiv.swap_apply_of_ne_of_ne ua ub,
      Equiv.swap_apply_of_ne_of_ne va vb] using e
  have aut : Auto R g := by
    refine ⟨g.bijective, fun u v => ⟨fun e => ?_, fun e => pres e⟩⟩
    simpa [g] using pres e
  simpa [g] using (congrFun (h g aut) a).symm

theorem complete_not_asym (loop : Loopless R) (c : Complete R) (ne : x ≠ y) : ¬ Asym R := by
  intro ha
  have hi (a : V) : Isolate (Comp R) a := fun b =>
    ⟨fun h => h.2 (c h.1), fun h => h.2 (c h.1)⟩
  exact ne (asym_few ((asym_comp loop).2 ha) x y (hi x) (hi y))

theorem leaf_fold (loop : Loopless R) (sym : ∀ a b, R a b → R b a)
    (leaf : LeafAt R x y) (z : V) (ne : x ≠ z) (e : R y z) : ¬ Core R := by
  have d (v : V) (a : R x v) : R z v := by
    rw [leaf.2 _ a]
    exact sym _ _ e
  exact dominated_not_core loop ne ⟨d,fun v a => sym _ _ (d v (sym _ _ a))⟩

theorem directed_leaf_fold (loop : Loopless R) (leaf : LeafAt (Under R) x y)
    (z : V) (ne : x ≠ z) (out : R x y → R z y) (inc : R y x → R y z) : ¬ Core R := by
  apply dominated_not_core loop ne
  constructor
  · intro v e; have eq := leaf.2 v (Or.inl e); subst v; exact out e
  · intro v e; have eq := leaf.2 v (Or.inr e); subst v; exact inc e

/-- An endpoint has exactly the two missing arcs to one partner. -/
def BadDigon (R : Network V) (x y : V) :=
  x ≠ y ∧ ¬R x y ∧ ¬R y x ∧ ∀ z, z ≠ y → z ≠ x → R y z ∧ R z y

theorem digon_fold (loop : Loopless R) (h : BadDigon R x y) : ¬Core R := by
  obtain ⟨ne,n1,n2,rest⟩ := h
  apply dominated_not_core loop ne
  constructor
  · intro z e
    exact (rest z (fun h => n1 (h ▸ e)) (fun h => loop x (h ▸ e))).1
  · intro z e
    exact (rest z (fun h => n2 (h ▸ e)) (fun h => loop x (h ▸ e))).2

theorem complement_leaf (loop : Loopless R) (sym : ∀ a b, R a b → R b a)
    (h : LeafAt (Comp R) y x) : ¬ Core R := by
  apply digon_fold loop (x := x) (y := y)
  refine ⟨h.1.1.symm, fun e => h.1.2 (sym _ _ e), h.1.2, ?_⟩
  intro z zy zx
  have e : R y z := by
    by_contra hn
    exact zx (h.2 _ ⟨zy.symm,hn⟩)
  exact ⟨e,sym _ _ e⟩

/-- A digon in the complementary digraph, as in Lemma 3.5. -/
def Hole (R : Network V) (a b : V) := a ≠ b ∧ ¬R a b ∧ ¬R b a
def Separated (R : Network V) :=
  ∀ a b c d, Hole R a b → Hole R c d → a ≠ c → a ≠ d → b ≠ c →
    b ≠ d ∧ R b c ∧ R c b
def NoCommonMiss (R : Network V) :=
  ∀ a b z, Hole R a b → z ≠ a → z ≠ b → (R a z ∨ R b z) ∧ (R z a ∨ R z b)

theorem core_iff_no_digon [Finite V] (loop : Loopless R)
    (sep : Separated R) (cm : NoCommonMiss R) :
    Core R ↔ ¬ ∃ a b, BadDigon R a b := by
  refine ⟨fun c ⟨_,_,h⟩ => digon_fold loop h c, fun hn => ?_⟩
  rw [core_iff_no_retraction]
  rintro ⟨g,hg,hi,ne⟩
  obtain ⟨a,ha⟩ : ∃ a, a ≠ g a := by
    by_contra! bad
    exact ne (funext fun x => (bad x).symm)
  have hole (x) (hx : x ≠ g x) : Hole R x (g x) := by
    refine ⟨hx,?_,?_⟩ <;> intro e <;> have h := hg e <;> rw [hi x] at h <;> exact loop _ h
  have e := hole a ha
  apply hn
  refine ⟨a,g a,ha,e.2.1,e.2.2,?_⟩
  intro z zb za
  by_cases hz : z = g z
  · have u := cm a (g a) z e za zb
    exact ⟨u.1.elim (fun h => by simpa only [← hz] using hg h) id,
      u.2.elim (fun h => by simpa only [← hz] using hg h) id⟩
  · have az : a ≠ g z := by
      intro hz'
      apply ha
      rw [hz',hi z]
    exact (sep a (g a) z (g z) e (hole z hz) za.symm az zb.symm).2
end RT
