module

public import RandomThresholds.GraphNecessary

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {p : ℕ → ℝ}
theorem graph_core_upper (hp : Valid p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, law false n (p n) Core ≤ F (z p n - K n) + p n^(n.choose 2) + ε := by
  filter_upwards [eventually_ge_atTop 3,(graph_necessary_uniform hp).close he] with n hn e
  have h : law false n (p n) Core ≤ prob (edges false n) (p n) GraphNecessary :=
    prob_mono _ _ (hp.closed n) fun _ _ => graph_necessary hn
  change law false n (p n) Core ≤ graphCurve n (p n) + ε
  linarith only [h,e.2]

theorem graph_core_below (hp : Valid p)
    (hs : Tendsto (fun n => z p n - K n) atTop atBot) :
    Approx (fun n => law false n (p n) Core) (fun n : ℕ => p n^(n.choose 2)) := by
  have h := graph_necessary_uniform hp
  unfold Approx at h
  have a := h.add (curveF.bot.comp hs)
  rw [add_zero] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a ?_ ?_
  · exact Eventually.of_forall fun n => (dense_graph_bound n (hp.closed n)).1
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have e : law false n (p n) Core ≤ prob (edges false n) (p n) GraphNecessary :=
      prob_mono _ _ (hp.closed n) fun _ _ => graph_necessary hn
    simp only [graphCurve,Function.comp_apply,z]
    linarith only [e]

theorem graph_rigid_below (hp : Valid p)
    (hs : Tendsto (fun n => z p n - K n) atTop atBot) :
    Tendsto (fun n => law false n (p n) Rigid) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (graph_core_below hp hs)
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (graph_bounds hn (hp.closed n)).snd

theorem graph_core_zero (hp : Valid p)
    (hs : Tendsto (fun n => z p n - K n) atTop atBot)
    (he : Tendsto (fun n : ℕ => (n:ℝ)^2*(1-p n)) atTop atTop) :
    Tendsto (fun n => law false n (p n) Core) atTop (𝓝 0) :=
  (graph_core_below hp hs).limit.mpr (complete_zero hp he)
end RT
