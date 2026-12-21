module

public import RandomThresholds.SharpDigits

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma profile_top (δ : ℝ) : Tendsto (profile δ) atTop (𝓝 0) := by
  have e := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  simp only [pow_one] at e
  have g := (e.add (tendsto_exp_neg_atTop_nhds_zero.const_mul δ)).mul
    tendsto_exp_neg_atTop_nhds_zero.neg.rexp
  rw [mul_zero,add_zero,zero_mul] at g
  exact g.congr' (Eventually.of_forall fun t => by
    dsimp only [profile,slopeF,F]
    ring)

lemma profile_bot {δ : ℝ} (h : 0 ≤ δ) : Tendsto (profile δ) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _
    ((profile_top δ).comp tendsto_neg_atBot_atTop)
  filter_upwards [eventually_lt_atBot 0] with t ht using (profile_abs_reflect h ht).le

lemma peak_convergence {δ : ℝ} (hd : 0 ≤ δ) {u : ℕ → ℝ} :
    Tendsto (fun n => |profile δ (u n)|) atTop (𝓝 (peakValue δ)) ↔
      Tendsto u atTop (𝓝 (peakOffset δ)) := by
  constructor
  · intro g
    apply Metric.tendsto_nhds.mpr
    intro ε he
    by_contra fail
    have bad := not_eventually.mp fail
    choose v hv hb using frequently_atTop.mp bad
    obtain ⟨w,hw,e⟩ := scale_subseq (u ∘ v)
    have y := ((tendsto_atTop_mono hv tendsto_id).comp hw)
    have a : Tendsto (fun n => |profile δ ((u ∘ v ∘ w) n)|) atTop (𝓝 (peakValue δ)) :=
      g.comp y
    have ne := (peakValue_pos hd).ne'
    rcases e with e|e|⟨t,e⟩
    · have b := ((profile_bot hd).comp e).abs
      rw [abs_zero] at b
      exact ne (tendsto_nhds_unique a b)
    · have b := ((profile_top δ).comp e).abs
      rw [abs_zero] at b
      exact ne (tendsto_nhds_unique a b)
    · have b := (((profile_cont δ).tendsto t).comp e).abs
      have eq := (profile_maximum hd t).2.mp (tendsto_nhds_unique b a)
      rw [eq] at e
      obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp e ε he).exists
      exact hb (w i) hi
  · intro h
    have g := (((profile_cont δ).tendsto _).comp h).abs
    rw [(profile_maximum hd _).2.mpr rfl] at g
    exact g

lemma refined_abs_approx (i : DegreeRow) {p : ℕ → ℝ} (hp : Valid p) :
    Tendsto (fun n => L n*|refinedBias i n (p n)| -
      |profile (rowShift i (p n)) (rowOffset i n (p n))|) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ profileCost_zero
  filter_upwards [profile_order_eventual] with n o
  have a := (abs_abs_sub_abs_le _ _).trans (o.bias_profile i (hp n))
  rwa [abs_mul,abs_of_pos o.pos] at a

theorem refined_abs_limit (i : DegreeRow) {p : ℕ → ℝ} (hp : Valid p) {a : ℝ} :
    Tendsto (fun n => L n*|refinedBias i n (p n)|) atTop (𝓝 a) ↔
    Tendsto (fun n => |profile (rowShift i (p n)) (rowOffset i n (p n))|) atTop (𝓝 a) := by
  constructor
  · intro h
    simpa only [sub_sub_cancel,sub_zero] using h.sub (refined_abs_approx i hp)
  · intro h
    simpa only [sub_add_cancel,zero_add] using (refined_abs_approx i hp).add h

end RT
