module

public import RandomThresholds.CoreIsoLaw

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma common_mark_bound {E : Type*} {s : Finset E} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (A B F : Finset E → Prop) (h : ∀ u, u ⊆ s → A u → B u) :
    |prob s p (fun u => A u ∧ F u) - prob s p (fun u => B u ∧ F u)| ≤
      prob s p B-prob s p A := by
  have a : prob s p (fun u => A u ∧ F u) ≤ prob s p (fun u => B u ∧ F u) :=
    prob_mono _ _ hp fun u hu v => ⟨h u hu v.1,v.2⟩
  rw [abs_of_nonpos (sub_nonpos.mpr a),neg_sub]
  unfold prob avg
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro u hu
  rw [← mul_sub,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _ hp _)
  have e := h u (mem_powerset.mp hu)
  by_cases k : A u
  · simp [k,e k]
  · by_cases j : B u <;> by_cases b : F u <;> simp [j,k,b,ind]

lemma full_mark (n : ℕ) (p : ℝ) (P : ℕ → Prop) :
    prob (edges false n) p (fun u => u = edges false n ∧ P (NumIsolates (Comp (net false u)))) =
      p^(n.choose 2)*ind (P n) := by
  have h : NumIsolates (Comp (net false (edges false n))) = n := by
    have g (i : Fin n) : Isolate (Comp (net false (edges false n))) i :=
      fun _ => ⟨fun e => e.2 (net_full false e.1),fun e => e.2 (net_full false e.1)⟩
    simp [NumIsolates,g]
  rw [prob_congr _ _ (B:=fun u => u = edges false n ∧ P n) (by
    intro u _
    by_cases e : u = edges false n
    · subst u;rw [h]
    · simp [e])]
  by_cases a : P n
  · simp only [a,and_true,ind,ite_true,mul_one]
    rw [prob_atom _ _ (Subset.refl _)]
    simp [wt,edges_G]
  · simp [a,prob,ind]

lemma RateOrder.coreIso_early (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hd : n*(1-p) ≤ 99/100*L n) (P : ℕ → Prop) :
    |coreIsoLaw n p P - p^(n.choose 2)*ind (P n)| ≤ 88*symRate n := by
  have g := o.sparse_leaves_rate (flip_open hp) (by rwa [trial_G])
  have b := comp_leaf_bound n (Set.Ioo_subset_Icc_self (flip_open hp))
  rw [sub_sub_cancel] at b g
  have a := common_mark_bound (s:=edges false n) (Set.Ioo_subset_Icc_self hp)
    (fun u => u = edges false n) (fun u => Core (net false u))
    (fun u => P (NumIsolates (Comp (net false u)))) (by rintro _ _ rfl;exact core_full _ _)
  have e : prob (edges false n) p (fun u => u = edges false n) = p^(n.choose 2) := by
    rw [prob_atom _ _ (Subset.refl _)]
    simp [wt,edges_G]
  rw [full_mark,e,abs_sub_comm] at a
  exact a.trans (by change law false n p Core-_ ≤ _;linarith only [b,g])

end RT
