module

public import RandomThresholds.ProfileDecimals

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma peak_formula {δ : ℝ} (h : 0 ≤ δ) :
    peakValue δ = (peakOffset δ + δ-1)*exp (-exp (-peakOffset δ)) := by
  have e := (peak_spec h).2
  unfold peakEq at e
  rw [peakValue,profile,slopeF,F,mul_comm (exp _) (exp (-peakOffset δ)),← mul_assoc]
  congr 1
  linarith

lemma peak_intensity {δ l u : ℝ} (h : 0 ≤ δ)
    (a : 1 < (peakOffset δ + δ)*(1-l)) (b : (peakOffset δ + δ)*(1-u) < 1) :
    l < exp (-peakOffset δ) ∧ exp (-peakOffset δ) < u := by
  have f := (peak_spec h).1.1
  have e := (peak_spec h).2
  unfold peakEq at e
  constructor <;> apply lt_of_mul_lt_mul_left _ (show 0 ≤ peakOffset δ + δ by positivity)
    <;> linarith

set_option maxHeartbeats 1200000 in
theorem peakValue_one_digits :
    0.516062949723 < peakValue 1 ∧ peakValue 1 < 0.516062949726 := by
  have g := peak_one_bracket
  have h : 0.446432978428 < exp (-peakOffset 1) ∧ exp (-peakOffset 1) < 0.446432978429 :=
    peak_intensity zero_le_one (by linarith [g.1]) (by linarith [g.2])
  have a : 0.63990664629681 < exp (-0.446432978429) := by
    apply exp16_lower <;> norm_num [expTen]
  have b : exp (-0.446432978428) < 0.63990664629746 := by
    apply exp16_upper <;> norm_num [expTen]
  have v := a.trans (exp_lt_exp.mpr (neg_lt_neg h.2))
  have w := (exp_lt_exp.mpr (neg_lt_neg h.1)).trans b
  rw [peak_formula zero_le_one,add_sub_cancel_right]
  constructor <;> nlinarith only [g.1,g.2,v,w]

set_option maxHeartbeats 1200000 in
theorem peakValue_zero_digits :
    0.270053371317 < peakValue 0 ∧ peakValue 0 < 0.270053371319 := by
  have g := peak_zero_bracket
  have h : 0.259246356648 < exp (-peakOffset 0) ∧ exp (-peakOffset 0) < 0.259246356649 :=
    peak_intensity le_rfl (by linarith [g.1]) (by linarith [g.2])
  have a : 0.77163290272978 < exp (-0.259246356649) := by
    apply exp16_lower <;> norm_num [expTen]
  have b : exp (-0.259246356648) < 0.77163290273057 := by
    apply exp16_upper <;> norm_num [expTen]
  have v := a.trans (exp_lt_exp.mpr (neg_lt_neg h.2))
  have w := (exp_lt_exp.mpr (neg_lt_neg h.1)).trans b
  rw [peak_formula le_rfl,add_zero]
  constructor <;> nlinarith only [g.1,g.2,v,w]

theorem sharp_refined_digits :
    ∃ a ∈ Set.Ioo (0.806465994236:ℝ) 0.806465994237,
      a*exp a = a+1 ∧ (a+1)*slopeF a ∈ Set.Ioo (0.516062949723:ℝ) 0.516062949726 ∧
      Tendsto (fun n : ℕ => log n*refinedError n) atTop (𝓝 ((a+1)*slopeF a)) :=
  ⟨_,peak_one_bracket,peakEq_iff.mp (peak_spec zero_le_one).2,peakValue_one_digits,
    sharp_refined_rate⟩

end RT
