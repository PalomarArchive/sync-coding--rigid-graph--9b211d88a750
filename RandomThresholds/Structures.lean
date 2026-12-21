module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-! A single relation formalism, for symmetric and directed loopless inputs. -/
open Function
namespace RT

variable {V : Type*}
abbrev Network (V : Type*) := V → V → Prop

def Pres (R : Network V) (f : V → V) := ∀ ⦃x y⦄, R x y → R (f x) (f y)
def Auto (R : Network V) (f : V → V) := Bijective f ∧ ∀ x y, R (f x) (f y) ↔ R x y
def Asym (R : Network V) := ∀ f, Auto R f → f = id
def Core (R : Network V) := ∀ f, Pres R f → Injective f
def Rigid (R : Network V) := ∀ f, Pres R f → f = id
def Idempotent (g : V → V) := ∀ x, g (g x) = g x
def Proper (R : Network V) (f : V → V) := Pres R f ∧ Idempotent f ∧ f ≠ id
def Loopless (R : Network V) := ∀ x, ¬ R x x
def Comp (R : Network V) : Network V := fun x y => x ≠ y ∧ ¬ R x y
def Under (R : Network V) : Network V := fun x y => R x y ∨ R y x
def Mutual (R : Network V) : Network V := fun x y => R x y ∧ R y x
def Complete (R : Network V) := ∀ ⦃x y⦄, x ≠ y → R x y

variable {R : Network V} {f : V → V}

theorem Pres.iter (h : Pres R f) (n : ℕ) : Pres R f^[n] := by
  induction n with
  | zero => exact fun _ _ e => e
  | succ n ih => exact fun _ _ e => ih (h e)

theorem Pres.under (h : Pres R f) : Pres (Under R) f :=
  fun _ _ e => Or.imp (fun a => h a) (fun a => h a) e

theorem Pres.mutual (h : Pres R f) : Pres (Mutual R) f :=
  fun _ _ e => ⟨h e.1, h e.2⟩

theorem core_of_under (h : Core (Under R)) : Core R := fun g hg => h g hg.under
theorem core_of_mutual (h : Core (Mutual R)) : Core R := fun g hg => h g hg.mutual

theorem core_of_tournament_cover (h : Loopless R)
    (cov : Complete (Under R)) : Core R := by
  intro g hg a b hab
  by_contra ne
  rcases cov ne with e | e
  · have eh := hg e; rw [hab] at eh; exact h _ eh
  · have eh := hg e; rw [hab] at eh; exact h _ eh

theorem positive_idempotent [Finite V] (g : V → V) :
    ∃ m : ℕ, 0 < m ∧ Idempotent g^[m] := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨i,j,hij,heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => g^[n])
  obtain ⟨a,b,hab,he⟩ : ∃ a b : ℕ, a < b ∧ g^[a] = g^[b] := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨i,j,h,heq⟩
    · exact ⟨j,i,h,heq.symm⟩
  let d := b - a
  have hd : 0 < d := Nat.sub_pos_of_lt hab
  let m := d * (a+1)
  have ha : a ≤ m := le_trans (Nat.le_succ a) (Nat.le_mul_of_pos_left _ hd)
  refine ⟨m,Nat.mul_pos hd (Nat.succ_pos _),?_⟩
  have per (x : V) : g^[d] (g^[a] x) = g^[a] x := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hab.le, ← he]
  intro x
  have hm : g^[m] x = g^[a] (g^[m-a] x) := by
    rw [← iterate_add_apply, Nat.add_sub_of_le ha]
  rw [hm]
  change g^[d * (a+1)] _ = _
  rw [iterate_mul]
  exact iterate_fixed (per _) _

theorem inj_auto [Finite V] (h : Pres R f) (hi : Injective f) : Auto R f := by
  obtain ⟨m,hm,hid⟩ := positive_idempotent f
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hf (x : V) : f^[k] (f x) = x := hi.iterate (k+1) (hid x)
  refine ⟨⟨hi,Finite.surjective_of_injective hi⟩,fun x y => ⟨?_,fun e => h e⟩⟩
  intro e
  simpa only [hf] using h.iter k e

theorem core_iff_auto [Finite V] : Core R ↔ ∀ g, Pres R g → Auto R g :=
  ⟨fun h g hg => inj_auto hg (h g hg), fun h g hg => (h g hg).1.1⟩

theorem core_iff_no_retraction [Finite V] : Core R ↔ ¬ ∃ g, Proper R g := by
  constructor
  · rintro h ⟨g,hg,hi,hn⟩
    exact hn (funext fun x => h g hg (hi x))
  · intro h g hg x y hxy
    obtain ⟨m,hm,hi⟩ := positive_idempotent g
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have he : g^[k+1] = id := by
      by_contra hn
      exact h ⟨_,hg.iter _,hi,hn⟩
    have hh : g^[k+1] x = g^[k+1] y := congrArg g^[k] hxy
    rwa [he] at hh

theorem rigid_iff [Finite V] : Rigid R ↔ Asym R ∧ Core R := by
  constructor
  · intro h
    refine ⟨fun g hg => h g (fun a b => (hg.2 a b).2),?_⟩
    intro g hg
    rw [h g hg]
    exact injective_id
  · exact fun h g hg => h.1 g (inj_auto hg (h.2 g hg))

theorem Auto.compGraph (h : Auto R f) : Auto (Comp R) f := by
  refine ⟨h.1,fun x y => ?_⟩
  simp only [Comp, ne_eq, h.1.1.eq_iff, h.2]

theorem comp_invol (h : Loopless R) : Comp (Comp R) = R := by
  funext x y
  apply propext
  by_cases e : x = y
  · subst y; simp [Comp,h x]
  · simp [Comp,e]

theorem asym_comp (h : Loopless R) : Asym (Comp R) ↔ Asym R := by
  refine ⟨fun a g hg => a g hg.compGraph,?_⟩
  intro a g hg
  apply a
  rw [← comp_invol h]
  exact hg.compGraph

theorem asym_of_under (h : Asym (Under R)) : Asym R := by
  intro g hg
  apply h
  exact ⟨hg.1,fun x y => or_congr (hg.2 x y) (hg.2 y x)⟩

end RT
