module

public import RandomThresholds.SupportLimits

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {r : ℕ → ℝ} {a : ℝ}

theorem graph_min_two_zero_iff (hp : Valid r) :
    Tendsto (fun n => law false n (r n) (MinSupport 2)) atTop (𝓝 0) ↔
      Tendsto (w r) atTop atTop := by
  rw [(graph_min_two hp).limit]
  refine ⟨fun g => tendsto_atTop.mpr fun C => ?_,complete_zero hp⟩
  filter_upwards [small_w_dense (p:=r) C,g.eventually (gt_mem_nhds (exp_pos (-C)))] with n h e
  by_contra! v
  exact not_lt_of_ge ((exp_le_exp.mpr (neg_le_neg v.le)).trans (power_lower hp (h v.le))) e

theorem graph_min_two_one_iff (hp : Valid r) :
    Tendsto (fun n => law false n (r n) (MinSupport 2)) atTop (𝓝 1) ↔
      Tendsto (w r) atTop (𝓝 0) := by
  rw [(graph_min_two hp).limit]
  constructor
  · intro g
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have a : exp (-ε/4) < 1 := exp_lt_one_iff.mpr (by linarith)
    filter_upwards [eventually_ge_atTop 2,g.eventually (lt_mem_nhds a)] with n h e
    have v : 0 ≤ w r n := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hp n).2.le)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg v]
    have b := exp_lt_exp.mp (lt_of_lt_of_le e (power_upper hp h))
    linarith
  · intro h
    simpa using complete_limit hp h

theorem graph_min_two_window (hp : Valid r) (h : Tendsto (w r) atTop (𝓝 a)) :
    Tendsto (fun n => law false n (r n) (MinSupport 2)) atTop (𝓝 (exp (-a/2))) :=
  (graph_min_two hp).limit.mpr (complete_limit hp h)

theorem digraph_min_two_zero_iff (hp : Valid r) :
    Tendsto (fun n => law true n (r n) (MinSupport 2)) atTop (𝓝 0) ↔
      Tendsto (y r) atTop atTop := by
  rw [(digraph_min_two hp).limit]
  have nn (n : ℕ) : 0 ≤ t r n := mul_nonneg (by positivity) (sub_nonneg.mpr (hp n).2.le)
  constructor
  · intro g
    obtain ⟨s,_,_,_,_,hm⟩ := unique_minimum
    apply tendsto_atTop.mpr
    intro a
    have v := sub_pos.mpr (curveA.lt a)
    filter_upwards [g.eventually (gt_mem_nhds (mul_pos (dc_pos s) v))] with n hn
    by_contra! bad
    have e : Dcore s ≤ Dcore (t r n) := by
      rcases eq_or_ne (t r n) s with eq|ne
      · exact eq ▸ le_rfl
      · exact (hm _ (nn n) ne).le
    exact not_lt_of_ge (mul_le_mul e (sub_le_sub_left (curveA.mono bad.le) _)
      v.le (dc_pos _).le) hn
  · intro h
    have g := (tendsto_const_nhds (x:=(1:ℝ))).sub (curveA.top.comp h)
    rw [sub_self] at g
    exact squeeze_zero' (Eventually.of_forall fun _ =>
      mul_nonneg (dc_pos _).le (sub_nonneg.mpr (curveA.lt _).le))
      (Eventually.of_forall fun n => mul_le_of_le_one_left
        (sub_nonneg.mpr (curveA.lt _).le) (dc_le (nn n))) g

theorem digraph_min_two_one_iff (hp : Valid r) :
    Tendsto (fun n => law true n (r n) (MinSupport 2)) atTop (𝓝 1) ↔
      Tendsto (y r) atTop atBot ∧ Tendsto (fun n => t r n+(t r n)⁻¹) atTop atTop := by
  have pos : ∀ᶠ n in atTop, 0 < t r n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_pos (by positivity) (sub_pos.mpr (hp n).2)
  rw [(digraph_min_two hp).limit,← dc_one_iff pos,← curveA.toZero]
  constructor
  · intro g
    have a : Tendsto (fun n => 1-A (y r n)) atTop (𝓝 1) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' g tendsto_const_nhds
      · exact pos.mono fun n hn => mul_le_of_le_one_left
          (sub_nonneg.mpr (curveA.lt _).le) (dc_le hn.le)
      · exact Eventually.of_forall fun _ => sub_le_self _ (curveA.pos _).le
    have b := (tendsto_const_nhds (x:=(1:ℝ))).sub a
    simp only [sub_sub_cancel,sub_self] at b
    exact ⟨b,tendsto_of_tendsto_of_tendsto_of_le_of_le' g tendsto_const_nhds
      (Eventually.of_forall fun _ => mul_le_of_le_one_right (dc_pos _).le
        (sub_le_self _ (curveA.pos _).le)) (pos.mono fun _ h => dc_le h.le)⟩
  · rintro ⟨a,b⟩
    simpa using b.mul ((tendsto_const_nhds (x:=(1:ℝ))).sub a)

end RT
