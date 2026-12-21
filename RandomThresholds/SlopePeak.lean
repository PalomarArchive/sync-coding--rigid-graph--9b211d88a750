module

public import RandomThresholds.SignedError

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma slopeF_exp (x : ℝ) : slopeF x = exp (-exp (-x)-x) := by
  rw [slopeF,F,← exp_add,sub_eq_add_neg]

lemma slopeF_cont : Continuous slopeF := by
  unfold slopeF F
  fun_prop

lemma slopeF_strict {x : ℝ} (h : x ≠ 0) : slopeF x < exp (-1) := by
  rw [slopeF_exp,exp_lt_exp]
  linarith only [add_one_lt_exp (neg_ne_zero.mpr h)]

lemma slopeF_mono_neg {x y : ℝ} (h : x ≤ y) (hy : y ≤ 0) : slopeF x ≤ slopeF y := by
  rw [slopeF_exp,slopeF_exp,exp_le_exp]
  have g := mul_le_mul_of_nonneg_right (add_one_le_exp (y-x)) (exp_pos (-y)).le
  rw [← exp_add,show y-x + -y = -x by ring] at g
  have b := one_le_exp_iff.mpr (neg_nonneg.mpr hy)
  linarith only [g,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h)]

lemma slopeF_anti_pos {x y : ℝ} (h : x ≤ y) (hx : 0 ≤ x) : slopeF y ≤ slopeF x := by
  rw [slopeF_exp,slopeF_exp,exp_le_exp]
  have g := mul_le_mul_of_nonneg_right (add_one_le_exp (x-y)) (exp_pos (-x)).le
  rw [← exp_add,show x-y + -x = -y by ring] at g
  have b := exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  linarith only [g,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h)]

theorem slopeF_peak {u : ℕ → ℝ} :
    Tendsto (fun n => slopeF (u n)) atTop (𝓝 (exp (-1))) ↔ Tendsto u atTop (𝓝 0) := by
  constructor
  · intro g
    rw [Metric.tendsto_nhds]
    intro ε he
    have a := slopeF_strict he.ne'
    have b := slopeF_strict (neg_ne_zero.mpr he.ne')
    filter_upwards [g.eventually (lt_mem_nhds a),g.eventually (lt_mem_nhds b)] with n ha hb
    rw [Real.dist_eq,sub_zero,abs_lt]
    constructor
    · exact lt_of_not_ge (fun v => (slopeF_mono_neg v (neg_nonpos.mpr he.le)).not_gt hb)
    · exact lt_of_not_ge (fun v => (slopeF_anti_pos v he.le).not_gt ha)
  · intro h
    rw [← slopeF_zero]
    exact (slopeF_cont.tendsto 0).comp h

lemma signed_error_approx (i : DegreeRow) {p : ℕ → ℝ} (hp : Valid p) :
    Tendsto (fun n => rowBias i n (p n)/slowRate n - slopeF (rowOffset i n (p n)))
      atTop (𝓝 0) := by
  have g : Tendsto (fun n => 110/log (L n)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop ll_top
  have e := g.neg
  rw [neg_zero] at e
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' e g
  · filter_upwards [table_order_eventual] with n o
    linarith only [(o.normalize_error (o.signed_error i (hp n))).1]
  · filter_upwards [table_order_eventual] with n o
    linarith only [(o.normalize_error (o.signed_error i (hp n))).2]

/-- Signed first-order profile at every fixed offset. -/
theorem row_bias_window (i : DegreeRow) {p : ℕ → ℝ} (hp : Valid p) {c : ℝ}
    (h : Tendsto (fun n => rowOffset i n (p n)) atTop (𝓝 c)) :
    Tendsto (fun n => rowBias i n (p n)/slowRate n) atTop (𝓝 (slopeF c)) := by
  have g := (signed_error_approx i hp).add ((slopeF_cont.tendsto c).comp h)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using g

theorem signed_peak_iff (i : DegreeRow) {p : ℕ → ℝ} (hp : Valid p) :
    Tendsto (fun n => rowBias i n (p n)/slowRate n) atTop (𝓝 (exp (-1))) ↔
    Tendsto (fun n => rowOffset i n (p n)) atTop (𝓝 0) := by
  constructor
  · intro h
    apply slopeF_peak.mp
    simpa only [sub_sub_cancel,sub_zero] using h.sub (signed_error_approx i hp)
  · intro h
    rw [← slopeF_zero]
    exact row_bias_window i hp h

end RT
