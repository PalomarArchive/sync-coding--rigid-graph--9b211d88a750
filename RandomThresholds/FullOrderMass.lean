module

public import RandomThresholds.ExtremeOrders

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma graph_extreme_order {u : Finset (Edge n)} (hu : u ⊆ edges false n)
    (e : autCount (net false u) = n.factorial) : u = edges false n ∨ u = ∅ := by
  by_cases z : u = ∅
  · exact Or.inr z
  obtain ⟨⟨i,j⟩,h⟩ := nonempty_iff_ne_empty.mpr z
  have a : i < j := by simpa [edges] using hu h
  have b : net false u i j := ⟨a.ne,by simpa [key,a.le] using h⟩
  have t := all_transitive e b a.ne
  apply Or.inl
  apply Subset.antisymm hu
  rintro ⟨x,y⟩ g
  have v : x < y := by simpa [edges] using g
  simpa [key,v.le] using (t v.ne).2

lemma graph_full_mass (n : ℕ) (p : ℝ) :
    prob (edges false n) p (fun u => u = edges false n) = p^(n.choose 2) := by
  rw [prob_atom _ _ (Subset.refl _)]
  simp [wt,edges_G]

lemma order_full_upper (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    law false n p (fun R => autCount R = n.factorial) ≤ p^(n.choose 2)+(1-p)^(n.choose 2) := by
  apply le_trans _ ((prob_or_le (edges false n) hp (· = edges false n) (· = ∅)).trans ?_)
  · exact prob_mono _ _ hp fun _ hu => graph_extreme_order hu
  rw [graph_full_mass,prob_atom _ _ (empty_subset _)]
  simp [wt,edges_G]

lemma full_mark_lower (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) {P : ℕ → Prop} (a : P n.factorial) :
    p^(n.choose 2) ≤ coreAutLaw false n p P := by
  rw [← graph_full_mass]
  apply prob_mono _ _ hp
  rintro _ _ rfl
  exact ⟨core_full _ _,by rwa [autCount_full (net_full _) net_loop]⟩

lemma graph_order_event (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) (P : ℕ → Prop) :
    |law false n p (fun R => P (autCount R)) - ind (P n.factorial)| ≤ 1-p^(n.choose 2) := by
  have a := law_unit false n hp (fun R => P (autCount R))
  by_cases e : P n.factorial
  · rw [ind,ite_eq_left e,abs_of_nonpos (sub_nonpos.mpr a.2)]
    linarith only [full_mark_lower n hp e,(coreAut_bounds (n:=n) false hp P).2.2.1]
  rw [ind,ite_eq_right e,sub_zero,abs_of_nonneg a.1]
  have f := full_mark_lower n hp (P:=fun i => ¬P i) e
  have g := f.trans (coreAut_bounds (n:=n) false hp (fun i => ¬P i)).2.2.1
  unfold law at *
  rw [prob_not] at g
  linarith only [g]

end RT
