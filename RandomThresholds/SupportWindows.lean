module

public import RandomThresholds.SupportThresholds

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {r : ℕ → ℝ} {a : ℝ}

theorem digraph_min_two_window (hp : Valid r) (h : Tendsto (y r) atTop (𝓝 a)) :
    Tendsto (fun n => law true n (r n) (MinSupport 2)) atTop (𝓝 (1-A a)) := by
  have ht : Tendsto (t r) atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [h.eventually (lt_mem_nhds (show a-1 < a by linarith)),
      log_top.eventually (eventually_ge_atTop (2*M-a+1))] with n e g
    change a-1 < 2*t r n-L n at e
    linarith
  apply (digraph_min_two hp).limit.mpr
  have g := (dc_top.comp ht).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).sub ((curveA.cont.tendsto a).comp h))
  rw [one_mul] at g
  exact g

theorem digraph_min_two_endpoint (hp : Valid r) (h : Tendsto (t r) atTop (𝓝 a)) :
    Tendsto (fun n => law true n (r n) (MinSupport 2)) atTop (𝓝 (Dcore a)) := by
  have hy : Tendsto (y r) atTop atBot := by
    apply tendsto_atBot.mpr
    intro M
    filter_upwards [h.eventually (gt_mem_nhds (show a < a+1 by linarith)),
      log_top.eventually (eventually_ge_atTop (2*a+2-M))] with n e g
    unfold y
    linarith
  apply (digraph_min_two hp).limit.mpr
  have g := ((dc_cont.tendsto a).comp h).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).sub (curveA.bot.comp hy))
  rw [sub_zero,mul_one] at g
  exact g

lemma min_one_limit_iff (d : Bool) (hp : Valid r) (a : ℝ) :
    Tendsto (fun n => law d n (r n) (MinSupport 1)) atTop (𝓝 a) ↔
      Tendsto (fun n => law d n (r n) Core) atTop (𝓝 (1-a)) := by
  rw [(min_one_law d hp).limit]
  constructor <;> intro g <;> simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub g

theorem graph_min_one_criteria (hp : Valid r) :
    (Tendsto (fun n => law false n (r n) (MinSupport 1)) atTop (𝓝 0) ↔
      Tendsto (upperG r) atTop atTop) ∧
    (Tendsto (fun n => law false n (r n) (MinSupport 1)) atTop (𝓝 1) ↔
      Tendsto (fun n => z r n-K n) atTop atBot ∧ Tendsto (w r) atTop atTop) := by
  rw [min_one_limit_iff false hp,min_one_limit_iff false hp,sub_zero,sub_self]
  exact ⟨graph_core_one_criterion hp,graph_core_zero_criterion hp⟩

theorem digraph_min_one_criteria (hp : Valid r) :
    (Tendsto (fun n => law true n (r n) (MinSupport 1)) atTop (𝓝 0) ↔
      Tendsto (x r) atTop atTop ∧ Tendsto (fun n => t r n+(t r n)⁻¹) atTop atTop) ∧
    (Tendsto (fun n => law true n (r n) (MinSupport 1)) atTop (𝓝 1) ↔
      Tendsto (x r) atTop atBot) := by
  rw [min_one_limit_iff true hp,min_one_limit_iff true hp,sub_zero,sub_self]
  exact ⟨digraph_core_one_criterion hp,digraph_core_zero_criterion hp⟩

end RT
