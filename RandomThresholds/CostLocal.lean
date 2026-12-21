module

public import RandomThresholds.CostCore

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {x : ℝ}

theorem CostOrder.graph_test (o : CostOrder n x) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    prob (edges false n) p GraphResidual ≤ 176*x := by
  rw [graph_residual_eq o.order3]
  have a := graph_necessary_bounds n (Set.Ioo_subset_Icc_self hp)
  rcases le_total p (1/2) with h|h
  · have e := o.twoPlus_cost false hp
    rw [trial_G] at e
    have g := (abs_le.mp (o.direct_core hp (by linarith))).1
    linarith only [g,e,a.fst,o.sym,o.positive]
  · have e := o.complement_test (flip_open hp)
    have g := (abs_le.mp (o.complement_core (flip_open hp) (by linarith))).1
    rw [sub_sub_cancel] at e g
    linarith only [g,e,a.snd,o.sym]

lemma CostOrder.leaf_exception (o : CostOrder n x) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    prob (edges false n) p leafException ≤ 40*x := by
  have c := Set.Ioo_subset_Icc_self hp
  rcases le_total (n*p) (99/100*L n) with h|h
  · have g := o.noFold_low (d:=false) hp (by rwa [trial_G])
    apply le_trans _ (g.trans (by linarith only [o.sym]))
    exact prob_mono _ _ c fun _ _ e => e.1
  rcases le_total (n*p) (L n^4) with v|v
  · have e := local_bound (by have := o.size;omega : 0 < n) (by linarith [o.large]) c
      ⟨by linarith only [o.pos,h],v⟩
    apply le_trans _ (e.trans (by linarith only [o.local_cost,o.positive]))
    exact prob_mono _ _ c fun _ _ a g => a.2 (noFold_local o.order2 a.1 g)
  · have e := o.high_degree false c (by linarith only [o.big,v,o.pos])
    have a : prob (edges false n) p leafException ≤
        prob (edges false n) p (fun u => ¬twoPlus false u) := prob_mono _ _ c fun _ _ j => j.2
    rw [prob_not] at a
    linarith only [a,e,twoPlus_markov false n c,o.inverse,o.positive]

theorem CostOrder.graph_fault (o : CostOrder n x) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    law false n p coreFault ≤ 216*x := by
  have c := Set.Ioo_subset_Icc_self hp
  apply le_trans _ (((prob_or_le _ c _ _).trans
    (add_le_add (o.leaf_exception hp) (o.graph_test hp))).trans (le_of_eq (by ring)))
  apply prob_mono _ _ c
  rintro u _ (h|⟨a,b⟩)
  · rw [local_core_graph] at h
    have v := graph_necessary (u:=u) o.order3
    exact Or.inr ⟨by_contra fun g => h (iff_of_false (mt v g) g),
      fun g => h (iff_of_true g (v g))⟩
  · by_cases j : twoPlus false u
    · exact Or.inr ⟨⟨j,noFold_complement a⟩,b⟩
    · exact Or.inl ⟨a,j⟩

end RT
