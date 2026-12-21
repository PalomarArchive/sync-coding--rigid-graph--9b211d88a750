module

public import RandomThresholds.GraphFold

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℕ → ℝ}

lemma fold_gap_eq (d : Bool) (n : ℕ) (r : ℝ) :
    prob (edges d n) r (FoldGap d) = law d n r NoFold - law d n r Core := by
  unfold law prob avg
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  by_cases h : Core (net d u)
  · simp [ind,FoldGap,h,core_noFold net_loop h]
  · simp [ind,FoldGap,h]

lemma fold_gap_limit (hp : Valid p) (g c : ℕ → ℝ)
    (a : Approx g c) (b : Approx (fun n => law true n (p n) Core) c)
    (w : ∀ n, law true n (p n) NoFold ≤ g n) :
    Tendsto (fun n => prob (edges true n) (p n) (FoldGap true)) atTop (𝓝 0) := by
  unfold Approx at a b
  have e := a.sub b
  rw [sub_self] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  apply Eventually.of_forall
  intro n
  rw [fold_gap_eq]
  linarith only [w n]

theorem digraph_fold_gap (hp : Valid p) :
    Tendsto (fun n => prob (edges true n) (p n) (FoldGap true)) atTop (𝓝 0) := by
  apply clip_limit p halfRate (fun n r => prob (edges true n) r (FoldGap true))
  · let q := p ⊓ halfRate
    have hq : Valid q := hp.min half_valid
    have hl : ∀ᶠ n in atTop, q n ≤ 1/2 := Eventually.of_forall fun _ => min_le_right _ _
    have a := twoPlus_uniform true hq
    unfold Approx at a
    have e := a.add (rare_noFold_vanish hq)
    rw [add_zero] at e
    apply fold_gap_limit hq (fun n => prob (edges true n) (q n) (twoPlus true) +
      prob (edges true n) (q n) rareNoFold) _ _ (core_digraph_sparse (marginals hq) hl)
    · intro n
      apply le_trans _ (prob_or_le _ (hq.closed n) _ _)
      exact prob_mono _ _ (hq.closed n) fun _ _ h => or_iff_not_imp_left.mpr fun g => ⟨h,g⟩
    · unfold Approx
      rw [x_leaf]
      exact e.congr' (Eventually.of_forall fun n => by dsimp; ring)
  · have hq := hp.max half_valid
    apply fold_gap_limit hq _ _ (no_bad_uniform hq)
      (directed_dense_core hq (Eventually.of_forall fun _ => le_max_right _ _))
    exact fun n => prob_mono _ _ (hq.closed n) fun _ _ h => noFold_noBad net_loop h

theorem fold_gap_zero (d : Bool) (hp : Valid p) :
    Tendsto (fun n => prob (edges d n) (p n) (FoldGap d)) atTop (𝓝 0) := by
  cases d
  · exact graph_fold_gap hp
  · exact digraph_fold_gap hp

theorem one_vertex_retraction (d : Bool) (hp : Valid p) :
    Tendsto (fun n => law d n (p n) (fun R => ¬Core R → SingleRetraction R)) atTop (𝓝 1) := by
  have e := (tendsto_const_nhds (x := (1:ℝ))).sub (fold_gap_zero d hp)
  rw [sub_zero] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' e tendsto_const_nhds ?_
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).2)
  apply Eventually.of_forall
  intro n
  rw [← prob_not]
  apply prob_mono _ _ (hp.closed n)
  exact fun _ _ h g => single_of_not_noFold net_loop fun a => h ⟨a,g⟩

theorem core_approx_noFold (d : Bool) (hp : Valid p) :
    Approx (fun n => law d n (p n) NoFold) (fun n => law d n (p n) Core) := by
  unfold Approx
  simp_rw [← fold_gap_eq]
  exact fold_gap_zero d hp
end RT
