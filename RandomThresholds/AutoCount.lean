module

public import RandomThresholds.SupportWindows

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

open Equiv
variable {R : Network (Fin n)}

def autSet (R : Network (Fin n)) : Finset (Perm (Fin n)) :=
  univ.filter (fun σ : Perm (Fin n) => Auto R σ)

def isoPerm (R : Network (Fin n)) : Finset (Perm (Fin n)) :=
  permsOfFinset (univ.filter (Isolate R))

def autCount (R : Network (Fin n)) := (autSet R).card

lemma mem_autSet (σ : Perm (Fin n)) : σ ∈ autSet R ↔ Auto R σ := by simp [autSet]

lemma mem_isoPerm (σ : Perm (Fin n)) :
    σ ∈ isoPerm R ↔ ∀ x, σ x ≠ x → Isolate R x := by
  simp only [isoPerm,mem_perms_of_finset_iff,mem_filter,mem_univ,true_and]

theorem isoPerm_le (R : Network (Fin n)) : isoPerm R ⊆ autSet R := by
  intro σ h
  rw [mem_isoPerm] at h
  apply (mem_autSet σ).mpr
  apply inj_auto _ σ.injective
  intro x y e
  have a : σ x = x := by_contra fun k => (h x k y).1 e
  have b : σ y = y := by_contra fun k => (h y k x).2 e
  rwa [a,b]

theorem autSet_eq (h : ¬MovesNonisolated R) : autSet R = isoPerm R := by
  apply Subset.antisymm _ (isoPerm_le R)
  intro σ a
  exact (mem_isoPerm σ).mpr fun x b => by_contra fun e => h ⟨σ,(mem_autSet σ).mp a,x,e,b⟩

lemma isoPerm_card (R : Network (Fin n)) : (isoPerm R).card = (NumIsolates R).factorial :=
  card_perms_of_finset _

lemma autCount_lower (R : Network (Fin n)) : (NumIsolates R).factorial ≤ autCount R :=
  (isoPerm_card R).symm.trans_le (card_le_card (isoPerm_le R))

lemma autCount_eq (h : ¬MovesNonisolated R) : autCount R = (NumIsolates R).factorial := by
  rw [autCount,autSet_eq h,isoPerm_card]

lemma autSet_comp (loop : Loopless R) : autSet (Comp R) = autSet R := by
  ext σ
  rw [mem_autSet,mem_autSet]
  exact ⟨fun h => by rw [← comp_invol loop];exact h.compGraph,Auto.compGraph⟩

lemma autCount_comp (loop : Loopless R) : autCount (Comp R) = autCount R := by
  rw [autCount,autSet_comp loop,autCount]

lemma asym_autCount (a : Asym R) : autCount R = 1 := by
  have g : autSet R = {1} := by
    ext σ
    rw [mem_autSet,mem_singleton]
    constructor
    · intro h
      apply Equiv.ext
      intro i
      exact congrFun (a σ h) i
    · rintro rfl
      exact ⟨(1 : Perm (Fin n)).bijective,fun _ _ => Iff.rfl⟩
  rw [autCount,g,card_singleton]

end RT
