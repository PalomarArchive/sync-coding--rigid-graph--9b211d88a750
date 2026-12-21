module

public import RandomThresholds.StarRate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {d : Bool} {p : ℕ → ℝ} {c ε : ℝ}

lemma starCost_zero {k : ℕ} (h : Tendsto p atTop (𝓝 0))
    (g : Tendsto (fun n => n*extMass d k n (p n)) atTop (𝓝 c)) :
    Tendsto (fun n => starCost d k n (p n)) atTop (𝓝 0) := by
  have a := (tendsto_const_nhds (x := (2:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have b := ((h.const_mul (4*b d:ℝ)).add a).mul (g.pow 2)
  rw [mul_zero,zero_add,zero_mul] at b
  exact b

lemma isolate_external_limit (hp : Valid p) (h : Tendsto (shift d p) atTop (𝓝 c)) :
    Tendsto (fun n => n*extMass d 0 n (p n)) atTop (𝓝 (exp (-c))) := by
  have a := ((tendsto_const_nhds (x := (1:ℝ))).sub (window_small d hp h).1).pow (b d)
  rw [sub_zero,one_pow] at a
  have e := (mean_iso_window d hp h).div a one_ne_zero
  rw [div_one] at e
  apply e.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [Pi.div_apply,meanIso,isoProb,extMass,cutoffMass,ite_true]
  rw [show b d*(n-1) = b d*(n-2)+b d by cases d <;> norm_num [b] <;> omega,pow_add,
    ← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ (sub_pos.mpr (hp n).2).ne')]

lemma tv_transfer {f : ℕ → (ℕ → Prop) → ℝ} {r a : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 c)) (hc : 0 < c)
    (h : ∀ n, 2 ≤ n → ∀ P, |f n P - poissonEvent (a n) P| ≤ r n) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ P, |f n P - poissonEvent c P| < ε := by
  have b := hr.add (ha.sub (tendsto_const_nhds (x := c))).abs
  rw [sub_self,abs_zero,zero_add] at b
  filter_upwards [eventually_ge_atTop 2,b.eventually (gt_mem_nhds he),
    ha.eventually (le_mem_nhds hc)] with n hn g e
  intro P
  exact lt_of_le_of_lt ((abs_sub_le _ (poissonEvent (a n) P) _).trans
    (add_le_add (h n hn P) (poissonEvent_lip e hc.le P))) g

theorem isolate_tv_window (hp : Valid p) (h : Tendsto (shift d p) atTop (𝓝 c)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ Q : ℕ → Prop,
      |law d n (p n) (fun R => Q (NumIsolates R)) - poissonEvent (exp (-c)) Q| < ε :=
  tv_transfer (f := fun n Q => law d n (p n) (fun R => Q (NumIsolates R)))
    (starCost_zero (window_small d hp h).1 (isolate_external_limit hp h))
    (mean_iso_window d hp h) (exp_pos _) (fun n hn => isolate_tv d hn (hp.closed n)) he

theorem leaf_tv_window (hp : Valid p) (h : Tendsto (leafShift d p) atTop (𝓝 c)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ Q : ℕ → Prop,
      |prob (edges d n) (p n) (fun u => Q (J d u)) - poissonEvent (exp (-c)) Q| < ε :=
  tv_transfer (f := fun n Q => prob (edges d n) (p n) (fun u => Q (J d u)))
    (starCost_zero (d := d) (k := 1) (window_scale hp h).1 (external_low_limit hp h 2))
    (external_one_limit hp h 1) (exp_pos _) (fun n hn => leaf_tv d hn (hp.closed n)) he

theorem low_tv_window (hp : Valid p) (h : Tendsto (leafShift d p) atTop (𝓝 c)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ Q : ℕ → Prop,
      |prob (edges d n) (p n) (fun u => Q (lowCount d u)) - poissonEvent (exp (-c)) Q| < ε :=
  tv_transfer (f := fun n Q => prob (edges d n) (p n) (fun u => Q (lowCount d u)))
    (starCost_zero (d := d) (k := 1) (window_scale hp h).1 (external_low_limit hp h 2))
    (external_low_limit hp h 1) (exp_pos _) (fun n hn => low_count_tv d hn (hp.closed n)) he

lemma low_zero_iff (d : Bool) (u : Finset (Edge n)) :
    lowCount d u = 0 ↔ twoPlus d u := by
  rw [lowCount,indicatorCount,card_eq_zero,eq_empty_iff_forall_notMem,twoPlus]
  apply forall_congr'
  intro i
  rw [mem_filter,degreeFlag]
  simp only [mem_univ,true_and]
  omega

theorem twoPlus_error (d : Bool) (hn : 2 ≤ n) {r : ℝ} (hp : r ∈ Set.Icc (0:ℝ) 1) :
    |prob (edges d n) r (twoPlus d) - exp (-(lowMean d n r))| ≤ starCost d 1 n r := by
  have e := low_count_tv d hn hp (fun k => k = 0)
  rw [poissonEvent_zero] at e
  simp_rw [low_zero_iff] at e
  exact e
end RT
