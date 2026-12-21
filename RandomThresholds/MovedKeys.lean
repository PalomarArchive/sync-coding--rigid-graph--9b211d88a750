module

public import RandomThresholds.OrbitBound
public import RandomThresholds.JointIsolates
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section
noncomputable section
namespace RT
open Real Finset Equiv
open scoped Classical

variable {n : ℕ}

def permutations (n k : ℕ) := (univ : Finset (Perm (Fin n))).filter fun σ => σ.support.card = k

theorem count_permutations (n k : ℕ) : (permutations n k).card ≤ n^k := by
  let S := powersetCard k (univ : Finset (Fin n))
  let P := fun U : Finset (Fin n) =>
    (univ : Finset (Perm {x : Fin n // x ∈ U})).image
      (fun σ => Perm.ofSubtype σ : Perm {x : Fin n // x ∈ U} → Perm (Fin n))
  have sub : permutations n k ⊆ S.biUnion P := by
    intro σ h
    have eq := (mem_filter.mp h).2
    refine mem_biUnion.mpr ⟨σ.support,mem_powersetCard.mpr ⟨subset_univ _,eq⟩,?_⟩
    have inv : ∀ x, σ x ∈ σ.support ↔ x ∈ σ.support := by
      intro x; simp [Perm.mem_support]
    exact mem_image.mpr ⟨σ.subtypePerm (p := fun x => x ∈ σ.support) inv,mem_univ _,
      Perm.ofSubtype_subtypePerm inv (fun _ h => Perm.mem_support.mpr h)⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ U ∈ S, (P U).card := card_biUnion_le
    _ ≤ ∑ _U ∈ S, k.factorial := by
      refine sum_le_sum fun U hU => card_image_le.trans ?_
      simp [Fintype.card_perm,(mem_powersetCard.mp hU).2]
    _ = n.descFactorial k := by simp [S,Nat.descFactorial_eq_factorial_mul_choose,mul_comm]
    _ ≤ _ := Nat.descFactorial_le_pow _ _

def keyMap (d : Bool) (σ : Perm (Fin n)) (e : Edge n) : Edge n :=
  if e ∈ edges d n then key d (σ e.1) (σ e.2) else e

lemma edge_ne {d : Bool} {e : Edge n} (he : e ∈ edges d n) : e.1 ≠ e.2 := by
  cases d <;> simp [edges] at he
  · exact he.ne
  · exact he

lemma edge_key {d : Bool} {e : Edge n} (he : e ∈ edges d n) : key d e.1 e.2 = e := by
  cases d
  · simp [edges] at he
    simp [key,he.le]
  · simp [key]

lemma keys_stable (d : Bool) (σ : Perm (Fin n)) : Stable (keyMap d σ) (edges d n) := by
  intro e
  by_cases h : e ∈ edges d n
  · rw [keyMap,ite_eq_left h]
    exact iff_of_true (key_mem d (σ.injective.ne (edge_ne h))) h
  · simp [keyMap,h]

lemma auto_stable {d : Bool} {σ : Perm (Fin n)} {u : Finset (Edge n)}
    (h : Auto (net d u) σ) : Stable (keyMap d σ) u := by
  intro e
  by_cases he : e ∈ edges d n
  · have h₁ := h.2 e.1 e.2
    have ne := edge_ne he
    rw [keyMap,ite_eq_left he]
    unfold net at h₁
    rw [edge_key he] at h₁
    exact ⟨fun h => (h₁.mp ⟨σ.injective.ne ne,h⟩).2,fun h => (h₁.mpr ⟨ne,h⟩).2⟩
  · simp [keyMap,he]

def touched (d : Bool) (U : Finset (Fin n)) := U.biUnion (star d)
lemma touched_sub (d : Bool) (U : Finset (Fin n)) : touched d U ⊆ edges d n := by
  intro e h
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  exact star_sub d i hi

lemma touched_size (d : Bool) (U : Finset (Fin n)) :
    ((touched d U).card:ℝ) = (b d:ℝ)*U.card*(n-((U.card:ℝ)+1)/2) := by
  rcases n.eq_zero_or_pos with h|h
  · subst n
    have e : U = ∅ := by ext x; exact Fin.elim0 x
    simp [e,touched]
  have hc := congrArg (Nat.cast : ℕ → ℝ) (incident_card d U)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub h,Nat.cast_one,Nat.cast_choose_two] at hc
  unfold touched
  linarith

lemma fixed_touch (d : Bool) (σ : Perm (Fin n)) :
    ((touched d σ.support).filter (fun e => keyMap d σ e = e)).card ≤ σ.support.card := by
  let g := fun i => (i,σ i)
  apply le_trans _ (card_image_le (f := g) (s := σ.support))
  apply card_le_card
  rintro ⟨a,c⟩ he
  obtain ⟨h,e⟩ := mem_filter.mp he
  have mem := touched_sub _ _ h
  obtain ⟨i,hi,hs⟩ := mem_biUnion.mp h
  have hop : a = i ∨ c = i := (mem_filter.mp hs).2
  have ne := Perm.mem_support.mp hi
  rw [keyMap,ite_eq_left mem] at e
  refine mem_image.mpr ⟨a,Perm.mem_support.mpr ?_,?_⟩
  all_goals
    cases d <;> simp [key,g] at e ⊢ <;> grind

theorem moved_key_count (d : Bool) (σ : Perm (Fin n)) :
    (b d:ℝ) * σ.support.card * (n - ((σ.support.card:ℝ)+1)/2) - σ.support.card ≤
      (((edges d n).filter (fun e => keyMap d σ e ≠ e)).card:ℝ) := by
  rw [← touched_size]
  have h := card_filter_add_card_filter_not (s := touched d σ.support) (fun e => keyMap d σ e = e)
  change ((touched d σ.support).filter (fun e => keyMap d σ e = e)).card +
    ((touched d σ.support).filter (fun e => keyMap d σ e ≠ e)).card = _ at h
  have g := fixed_touch d σ
  have e := card_le_card (filter_subset_filter (fun e => keyMap d σ e ≠ e)
    (touched_sub d σ.support))
  apply sub_le_iff_le_add.mpr
  exact_mod_cast (show (touched d σ.support).card ≤
    ((edges d n).filter (fun e => keyMap d σ e ≠ e)).card + σ.support.card by omega)

theorem auto_bound (d : Bool) (σ : Perm (Fin n)) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    law d n p (fun R => Auto R σ) ≤
    exp (-p*(1-p) * ((b d:ℝ)*σ.support.card*(n-((σ.support.card:ℝ)+1)/2) - σ.support.card)) := by
  apply le_trans _ ((prob_stable (keys_stable d σ) hp).trans _)
  · exact prob_mono _ _ hp (fun _ _ h => auto_stable h)
  · exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (moved_key_count d σ)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.1) (sub_nonneg.mpr hp.2)))
end RT
