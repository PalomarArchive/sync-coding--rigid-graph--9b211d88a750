module

public import RandomThresholds.UniformTable

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {i j : Edge n} {u : Finset (Edge n)}

/-- Replace a pair indicator by a function of the arcs outside the two stars of i. -/
def pairHit (j : Edge n) (u : Finset (Edge n)) := BadPair (net true u) j
def changed (i j : Edge n) (u : Finset (Edge n)) :=
  ¬(pairHit j u ↔ filled j {i} u)

lemma changed_hole (h : changed i j u) : Disjoint u (arcs j.1 j.2) := by
  by_cases e : pairHit j u
  · exact bad_hole e
  have g : filled j {i} u := by_contra fun f => h (iff_of_false e f)
  exact (disjoint_union_left.mp (bad_hole g)).1

lemma changed_both (h : pairHit i u ∧ changed i j u) :
    Disjoint u (holes (insert j {i})) := by
  simp only [holes,biUnion_insert,singleton_biUnion,disjoint_union_right]
  exact ⟨changed_hole h.2,bad_hole h.1⟩

lemma changed_requires (h : changed i j u) : ¬bridge j {i} ⊆ u := by
  intro e
  apply h
  simp only [filled,union_eq_left.mpr e,pairHit]

lemma bridge_charge {M : Finset (Edge n)} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hm : M ⊆ edges true n) (ha : j.1 ∉ ends {i}) (hc : j.2 ∉ ends {i})
    (dis : Disjoint (bridge j {i}) M) {P : Finset (Edge n) → Prop}
    (h : ∀ u, P u → Disjoint u M) (g : ∀ u, P u → changed i j u) :
    prob (edges true n) p P ≤ 8*(1-p)^(M.card+1) := by
  have a := relaxation_cost hp hm (inter_subset_left.trans (touched_sub _ _)) dis
    (fun _ => False) P h (fun u sub hu => changed_requires (g u hu) sub)
  have e : prob (edges true n) p (fun _ => False) = 0 := by simp [prob,ind]
  rw [e,zero_add] at a
  have c := bridge_size ha hc
  simp only [card_singleton,mul_one] at c
  exact a.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast c)
    (pow_nonneg (sub_nonneg.mpr hp.2) _))

lemma change_cost (hp : p ∈ Set.Icc (0:ℝ) 1) (hi : i ∈ edges false n)
    (hj : j ∈ edges false n) (hne : j ≠ i) :
    prob (edges true n) p (changed i j) ≤
      (if j ∈ closeKeys {i} then (1-p)^2 else 0) + 8*(1-p)^3 ∧
    prob (edges true n) p (fun u => pairHit i u ∧ changed i j u) ≤
      (if j ∈ closeKeys {i} then (1-p)^4 else 0) + 8*(1-p)^5 := by
  have hn := sub_nonneg.mpr hp.2
  have hm := (arcs_sub (edge_ne hj)).trans (star_sub true _)
  have hs : insert j {i} ⊆ edges false n := insert_subset hj (singleton_subset_iff.mpr hi)
  have c : (holes (insert j {i})).card = 4 := by rw [holes_card hs,card_pair hne]
  by_cases e : j ∈ closeKeys {i}
  · rw [ite_eq_left e,ite_eq_left e]
    constructor
    · apply le_add_of_le_of_nonneg _ (by positivity)
      have a := prob_avoid _ p hm
      rw [arcs_size (edge_ne hj)] at a
      rw [← a]
      exact prob_mono _ _ hp (fun _ _ h => changed_hole h)
    · apply le_add_of_le_of_nonneg _ (by positivity)
      have a := prob_avoid _ p (holes_sub hs)
      rw [c] at a
      rw [← a]
      exact prob_mono _ _ hp (fun _ _ h => changed_both h)
  · rw [ite_eq_right e,ite_eq_right e,zero_add,zero_add]
    have g := not_or.mp (show ¬(j.1 ∈ ends {i} ∨ j.2 ∈ ends {i}) from
      fun h => e (mem_filter.mpr ⟨hj,h⟩))
    have a := bridge_charge hp hm g.1 g.2 (bridge_disj g.1 g.2)
      (P := changed i j) (fun _ h => changed_hole h) (fun _ h => h)
    have b := bridge_charge hp (holes_sub hs) g.1 g.2 (bridge_holes j {i} g.1 g.2)
      (P := fun u => pairHit i u ∧ changed i j u) (fun _ h => changed_both h) (fun _ h => h.2)
    rw [arcs_size (edge_ne hj)] at a
    rw [c] at b
    exact ⟨a,b⟩
end RT
