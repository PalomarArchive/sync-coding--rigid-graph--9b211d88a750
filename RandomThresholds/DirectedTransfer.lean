module

public import RandomThresholds.Pushforward
public import RandomThresholds.PairFamilies

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ}
def mutualKeys (u : Finset (Edge n)) :=
  (edges false n).filter fun i => arcs i.1 i.2 ⊆ u

lemma mutual_net (u : Finset (Edge n)) :
    net false (mutualKeys u) = Mutual (net true u) := by
  funext a c
  apply propext
  rcases lt_trichotomy a c with h|h|h
  · simp [net,Mutual,mutualKeys,key,h.le,arcs,edges,insert_subset_iff,h,h.ne,h.ne.symm]
  · subst c; simp [net,Mutual]
  · simp [net,Mutual,mutualKeys,key,h.le,arcs,edges,insert_subset_iff,h,h.ne,h.ne.symm,and_comm]

lemma mutual_inclusion {S : Finset (Edge n)} (hs : S ⊆ edges false n) (u : Finset (Edge n)) :
    S ⊆ mutualKeys u ↔ holes S ⊆ u := by
  constructor
  · intro h e he
    obtain ⟨i,hi,ha⟩ := mem_biUnion.mp he
    exact (mem_filter.mp (h hi)).2 ha
  · intro h i hi
    exact mem_filter.mpr ⟨hs hi,fun e he => h (mem_biUnion.mpr ⟨i,hi,he⟩)⟩

theorem law_mutual (n : ℕ) (p : ℝ) (P : Network (Fin n) → Prop) :
    law true n p (fun R => P (Mutual R)) = law false n (p^2) P := by
  unfold law
  simp_rw [← mutual_net]
  apply prob_push (g := mutualKeys) (t := edges false n) (P := fun u => P (net false u))
    (fun _ _ => filter_subset _ _)
  intro S hs
  rw [prob_congr _ _ (fun u _ => mutual_inclusion hs u),prob_require _ _ (holes_sub hs),
    holes_card hs,pow_mul]

lemma under_comp_mutual {V : Type*} {R : Network V} (h : Loopless R) :
    Under R = Comp (Mutual (Comp R)) := by
  funext i j
  by_cases he : i = j
  · subst j; simp [Under,Comp,h i]
  · simp [Under,Comp,Mutual,he,Ne.symm he]; tauto

theorem law_under (n : ℕ) (p : ℝ) (P : Network (Fin n) → Prop) :
    law true n p (fun R => P (Under R)) = law false n (2*p-p^2) P := by
  calc
    _ = law true n p (fun R => P (Comp (Mutual (Comp R)))) := by
      apply prob_congr
      intro u _
      dsimp only
      rw [under_comp_mutual net_loop]
    _ = law true n (1-p) (fun R => P (Comp (Mutual R))) := law_comp p true (fun R => P (Comp (Mutual R)))
    _ = law false n ((1-p)^2) (fun R => P (Comp R)) := law_mutual n _ (fun R => P (Comp R))
    _ = law false n (2*p-p^2) P := by rw [law_comp,show 1-(1-p)^2 = 2*p-p^2 by ring]

theorem core_transfer (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    law false n (2*p-p^2) Core ≤ law true n p Core ∧
    law false n (p^2) Core ≤ law true n p Core := by
  rw [← law_under,← law_mutual]
  exact ⟨prob_mono _ _ hp fun _ _ h => core_of_under h,
    prob_mono _ _ hp fun _ _ h => core_of_mutual h⟩
end RT
