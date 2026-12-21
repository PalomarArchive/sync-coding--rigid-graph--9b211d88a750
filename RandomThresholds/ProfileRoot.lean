module

public import RandomThresholds.ImprovedTable

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma exp_odd_strict {x : ℝ} (h : 0 < x) : 2*x < exp x - exp (-x) := by
  let f := fun t : ℝ => exp t - exp (-t)
  have d : ∀ t, HasDerivAt f (exp t + exp (-t)) t := by
    intro t
    unfold f
    simpa using (hasDerivAt_id' t).exp.fun_sub (hasDerivAt_id' t).neg.exp
  have c : Continuous f := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  obtain ⟨t,v,g⟩ := exists_hasDerivAt_eq_slope f (fun t => exp t + exp (-t))
    h c.continuousOn (fun t _ => d t)
  have a : 1 < exp t := one_lt_exp_iff.mpr v.1
  have b : 2 < exp t + exp (-t) := by
    rw [exp_neg]
    apply lt_of_mul_lt_mul_right _ (exp_pos t).le
    rw [add_mul,inv_mul_cancel₀ (exp_pos _).ne']
    nlinarith [sq_pos_of_pos (sub_pos.mpr a)]
  have e := (eq_div_iff (sub_pos.mpr h).ne').mp g
  simp only [f,neg_zero,exp_zero,sub_self,sub_zero] at e
  exact (mul_lt_mul_of_pos_right b h).trans_eq e

lemma slopeF_reflect {x : ℝ} (h : x < 0) : slopeF x < slopeF (-x) := by
  rw [slopeF_exp,slopeF_exp,neg_neg,exp_lt_exp]
  have a := exp_odd_strict (neg_pos.mpr h)
  rw [neg_neg] at a
  linarith

def peakEq (δ x : ℝ) := (x+δ)*(1-exp (-x))

lemma peakEq_mono {δ : ℝ} (h : 0 ≤ δ) : StrictMonoOn (peakEq δ) (Set.Ici 0) := by
  intro x hx y _ g
  have a : 0 ≤ x := hx
  have b : 0 < y := a.trans_lt g
  have w := exp_lt_one_iff.mpr (neg_neg_of_pos b)
  unfold peakEq
  calc
    _ ≤ (x+δ)*(1-exp (-y)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg g.le)) _) (by linarith)
    _ < _ := mul_lt_mul_of_pos_right (by linarith) (by linarith)

lemma peakEq_root {δ : ℝ} (h : 0 ≤ δ) : ∃ x ∈ Set.Ioo (0:ℝ) 2, peakEq δ x = 1 := by
  have a : peakEq δ 0 < 1 := by simp [peakEq]
  have b : 1 < peakEq δ 2 := by
    have t : exp (-2) < 1/2 := by
      rw [exp_neg,← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [add_one_le_exp 2])
    unfold peakEq
    nlinarith
  have c : Continuous (peakEq δ) := by unfold peakEq;fun_prop
  exact intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 2) c.continuousOn ⟨a,b⟩

end RT
