module

public import RandomThresholds.AutomorphismSupport

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℕ → ℝ}

lemma probability_disagreement {E : Type*} (s : Finset E) (r : ℝ) (P Q : Finset E → Prop) :
    prob s r (fun u => ¬ (P u ↔ Q u)) =
    prob s r Q - prob s r P + 2*prob s r (fun u => P u ∧ ¬Q u) := by
  unfold prob avg
  rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  by_cases a : P u <;> by_cases b : Q u <;> simp [ind,a,b]; ring

theorem graph_core_degree_test (hp : Valid p) :
    Tendsto (fun n => prob (edges false n) (p n)
      (fun u => Core (net false u) ↔ GraphNecessary u)) atTop (𝓝 1) := by
  have a := (tendsto_const_nhds (x := (1:ℝ))).sub ((graph_core_iff_residual hp).mp (graph_core hp))
  rw [sub_zero] at a
  apply a.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [← prob_not]
  apply prob_congr
  intro u _
  have e : Core (net false u) → GraphNecessary u := graph_necessary hn
  unfold GraphResidual
  tauto

theorem sparse_degree_test (d : Bool) (hp : Valid p) (hs : ∀ᶠ n in atTop, p n ≤ 1/2) :
    Tendsto (fun n => prob (edges d n) (p n)
      (fun u => Core (net d u) ↔ twoPlus d u)) atTop (𝓝 1) := by
  have g : Approx (fun n => law d n (p n) Core) (fun n => F (leafShift d p n)) := by
    cases d
    · simpa [leafShift,sizeMean,b] using core_graph_sparse hp (marginals hp) hs
    · rw [← x_leaf]
      exact core_digraph_sparse (marginals hp) hs
  have b : Tendsto (fun n => prob (edges d n) (p n)
      (fun u => Core (net d u) ∧ ¬ twoPlus d u)) atTop (𝓝 0) := by
    cases d
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 3] with n hn
      have e (u : Finset (Edge n)) : ¬ (Core (net false u) ∧ ¬twoPlus false u) :=
        fun h => h.2 (graph_core_twoPlus hn h.1)
      simp [prob,avg,ind,e]
    · exact rare_core_vanish hp
  have a := twoPlus_uniform d hp
  unfold Approx at a g
  have e := (tendsto_const_nhds (x := (1:ℝ))).sub ((a.sub g).add (b.const_mul 2))
  rw [mul_zero,add_zero,sub_zero,sub_zero] at e
  apply e.congr'
  apply Eventually.of_forall
  intro n
  have z := probability_disagreement (edges d n) (p n) (fun u => Core (net d u)) (twoPlus d)
  rw [prob_not] at z
  unfold law
  linarith only [z]

theorem dense_graph_degree_test (hp : Valid p) (hs : ∀ᶠ n in atTop, 1/2 ≤ p n) :
    Tendsto (fun n => prob (edges false n) (p n)
      (fun u => Core (net false u) ↔ J false (edges false n \ u) = 0)) atTop (𝓝 1) := by
  have a := graph_core_degree_test hp
  have b : Tendsto (leafShift false p) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (linear_above_K (by norm_num : (0:ℝ)<1/2))
    filter_upwards [hs] with n hn
    simp only [leafShift,sizeMean,b,Bool.false_eq_true,ite_false,Nat.cast_one,one_mul]
    linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) n)]
  have e := (a.add (twoPlus_above hp b)).sub (tendsto_const_nhds (x := (1:ℝ)))
  rw [add_sub_cancel_right] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' e tendsto_const_nhds ?_
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).2)
  apply Eventually.of_forall
  intro n
  apply le_trans (prob_and_ge _ _ (hp.closed n) _ _)
  apply prob_mono _ _ (hp.closed n)
  intro u _ h
  exact ⟨fun e => (h.1.mp e).2,fun e => h.1.mpr ⟨h.2,e⟩⟩
end RT
