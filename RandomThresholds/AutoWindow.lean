module

public import RandomThresholds.AutoTV

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma autCount_flip (d : Bool) (n : ℕ) (p : ℝ) (P : ℕ → Prop) :
    law d n p (fun R => P (autCount R)) = law d n (1-p) (fun R => P (autCount R)) := by
  rw [← law_comp]
  apply prob_congr
  intro u _
  dsimp only
  rw [autCount_comp net_loop]

theorem RateOrder.autCount_tv (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hd : 99/100*L n ≤ trialMean d n (min p (1-p))) (P : ℕ → Prop) :
    |law d n p (fun R => P (autCount R)) -
      poissonEvent (isoTarget d n (min p (1-p))) (fun k => P (k.factorial))| ≤ 5*symRate n := by
  rcases le_total p (1-p) with h|h
  · rw [min_eq_left h] at hd ⊢
    exact o.autCount_direct hp (by linarith) hd P
  · rw [min_eq_right h] at hd ⊢
    rw [autCount_flip]
    exact o.autCount_direct (flip_open hp) (by linarith) hd P

def autOffset (d : Bool) (r : ℕ → ℝ) (n : ℕ) :=
  trialMean d n (min (r n) (1-r n))-L n

lemma auto_window_range {r : ℕ → ℝ} {x : ℝ}
    (h : Tendsto (autOffset d r) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, 99/100*L n ≤ trialMean d n (min (r n) (1-r n)) := by
  filter_upwards [h.eventually (lt_mem_nhds (show x-1<x by linarith)),
    log_top.eventually (eventually_ge_atTop (100*(1-x)))] with n e a
  unfold autOffset at e
  linarith

/-- Total variation convergence of the order of the automorphism group to K!
for K Poisson with parameter exp(-x). Either side of 1/2 is allowed at each n. -/
theorem autCount_window {r : ℕ → ℝ} (hp : Valid r) {x ε : ℝ}
    (h : Tendsto (autOffset d r) atTop (𝓝 x)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ P : ℕ → Prop,
      |law d n (r n) (fun R => P (autCount R)) -
        poissonEvent (exp (-x)) (fun k => P (k.factorial))| < ε := by
  have g := (h.neg.rexp.sub_const (exp (-x))).abs
  rw [sub_self,abs_zero] at g
  have a := (symRate_zero.const_mul 5).add g
  rw [mul_zero,zero_add] at a
  filter_upwards [auto_window_range h,rate_order_eventual,a.eventually (gt_mem_nhds he)]
    with n hn o e
  intro P
  have b := poissonEvent_lip (isoTarget_pos d n (min (r n) (1-r n))).le
    (exp_pos (-x)).le (fun k => P (k.factorial))
  exact ((abs_sub_le _ _ _).trans (add_le_add (o.autCount_tv (hp n) hn P) b)).trans_lt e

theorem autCount_limit {r : ℕ → ℝ} (hp : Valid r) {x : ℝ}
    (h : Tendsto (autOffset d r) atTop (𝓝 x)) (P : ℕ → Prop) :
    Tendsto (fun n => law d n (r n) (fun R => P (autCount R))) atTop
      (𝓝 (poissonEvent (exp (-x)) (fun k => P (k.factorial)))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [autCount_window hp h he] with n g
  rw [Real.dist_eq]
  exact g P

end RT
