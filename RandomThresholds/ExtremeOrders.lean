module

public import RandomThresholds.DeficitAttained

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

open Equiv
variable {R : Network (Fin n)}

lemma asym_iff_order_one : Asym R ↔ autCount R = 1 := by
  refine ⟨asym_autCount,?_⟩
  intro h f a
  let σ := Equiv.ofBijective f a.1
  have e : (1 : Perm (Fin n)) ∈ autSet R :=
    (mem_autSet _).mpr ⟨Function.bijective_id, fun _ _ => Iff.rfl⟩
  have t : σ ∈ autSet R := (mem_autSet _).mpr a
  have b := card_eq_one.mp h
  obtain ⟨i,hi⟩ := b
  rw [hi,mem_singleton] at e t
  exact congrArg Equiv.toFun (t.trans e.symm)

lemma all_permutations_iff : autCount R = n.factorial ↔ autSet R = univ := by
  have e : (univ : Finset (Perm (Fin n))).card = n.factorial := by
    simp [Fintype.card_perm]
  rw [autCount,← e]
  exact ⟨fun h => eq_of_subset_of_card_le (subset_univ _) h.ge,fun h => by rw [h]⟩

lemma autCount_full (h : Complete R) (a : Loopless R) : autCount R = n.factorial := by
  rw [all_permutations_iff]
  ext σ
  simp only [mem_autSet,mem_univ,iff_true]
  refine ⟨σ.bijective,fun i j => ?_⟩
  by_cases e : i = j
  · subst j
    simp [a i,a (σ i)]
  exact iff_of_true (h (σ.injective.ne e)) (h e)

lemma all_transitive (h : autCount R = n.factorial) {i j : Fin n}
    (e : R i j) (a : i ≠ j) : Complete R := by
  intro u v ne
  let σ := Equiv.swap i u
  let τ := Equiv.swap (σ j) v
  have g (ρ : Perm (Fin n)) : Auto R ρ := by
    rw [← mem_autSet,all_permutations_iff.mp h]
    exact mem_univ _
  have x : σ i = u := Equiv.swap_apply_left _ _
  have y : u ≠ σ j := by rw [← x];exact σ.injective.ne a
  have z := ((g τ).2 _ _).mpr (((g σ).2 _ _).mpr e)
  rw [x,show τ u = u from Equiv.swap_apply_of_ne_of_ne y ne,
    show τ (σ j) = v from Equiv.swap_apply_left _ _] at z
  exact z

end RT
