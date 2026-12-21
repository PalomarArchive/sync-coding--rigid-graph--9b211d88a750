module

public import RandomThresholds.CovProfile

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma covProfile_at_peak : covProfile (-log 2) = 2*exp (-2) := by
  rw [covProfile,F,neg_neg,exp_log (by norm_num : (0:ℝ) < 2)]
  ring

lemma covProfile_strict {x : ℝ} (h : x ≠ -log 2) : covProfile x < 2*exp (-2) := by
  let t := exp (-x)
  have a : t/2-1 ≠ 0 := by
    intro e
    have b : t = 2 := by linarith
    have c := congrArg log b
    unfold t at c
    rw [log_exp] at c
    exact h (by linarith)
  have b : t/2 < exp (t/2-1) := by linarith only [add_one_lt_exp a]
  have g := pow_lt_pow_left₀ b (by unfold t; positivity) (by decide : (2:ℕ) ≠ 0)
  rw [sq (exp _),← exp_add] at g
  have v := mul_lt_mul_of_pos_right g (exp_pos (-t))
  rw [← exp_add,show t/2-1+(t/2-1)+ -t = -2 by ring] at v
  change t^2/2*exp (-t) < _
  linarith only [v]

theorem covProfile_maximum (x : ℝ) : covProfile x ≤ 2*exp (-2) ∧
    (covProfile x = 2*exp (-2) ↔ x = -log 2) := by
  by_cases e : x = -log 2
  · rw [e,covProfile_at_peak]
    simp
  · exact ⟨(covProfile_strict e).le,iff_of_false (covProfile_strict e).ne e⟩

lemma covProfile_top : Tendsto covProfile atTop (𝓝 0) := by
  have h := ((tendsto_exp_neg_atTop_nhds_zero.pow 2).div_const 2).mul curveF.top
  norm_num at h
  exact h

lemma covProfile_bot : Tendsto covProfile atBot (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
  have g := h.div_const 2
  rw [zero_div] at g
  apply g.congr'
  exact Eventually.of_forall fun x => by dsimp only [Function.comp_apply,covProfile,F];ring

theorem covProfile_limit_iff {u : ℕ → ℝ} :
    Tendsto (fun n => covProfile (u n)) atTop (𝓝 (2*exp (-2))) ↔
      Tendsto u atTop (𝓝 (-log 2)) := by
  constructor
  · intro g
    apply Metric.tendsto_nhds.mpr
    intro ε he
    by_contra fail
    choose v hv hb using frequently_atTop.mp (not_eventually.mp fail)
    obtain ⟨w,hw,e⟩ := scale_subseq (u ∘ v)
    have a : Tendsto (fun n => covProfile ((u ∘ v ∘ w) n)) atTop (𝓝 (2*exp (-2))) :=
      g.comp ((tendsto_atTop_mono hv tendsto_id).comp hw)
    have ne : 2*exp (-2) ≠ 0 := by positivity
    rcases e with e|e|⟨t,e⟩
    · exact ne (tendsto_nhds_unique a (covProfile_bot.comp e))
    · exact ne (tendsto_nhds_unique a (covProfile_top.comp e))
    · have b := (covProfile_cont.tendsto t).comp e
      have eq := (covProfile_maximum t).2.mp (tendsto_nhds_unique b a)
      rw [eq] at e
      obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp e ε he).exists
      exact hb (w i) hi
  · intro h
    rw [← covProfile_at_peak]
    exact (covProfile_cont.tendsto _).comp h

theorem covariance_peak_iff (d : Bool) {p : ℕ → ℝ} (hp : Valid p) :
    Tendsto (fun n => L n^2*asymCoreCov d n (p n)) atTop (𝓝 (2*exp (-2))) ↔
      Tendsto (fun n => trialMean d n (p n)-K n) atTop (𝓝 (-log 2)) :=
  (Approx.limit (f:=fun n => L n^2*asymCoreCov d n (p n))
    (g:=fun n => covProfile (trialMean d n (p n)-K n))
    (covariance_difference hp d)).trans covProfile_limit_iff

end RT
