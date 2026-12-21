module

public import RandomThresholds.SharpRefinement

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma exp16_lower {x a : ℝ} (hx : |x/16| ≤ 0.14) (ha : 0 < expTen (x/16)-1/10^16)
    (g : a < (expTen (x/16)-1/10^16)^16) : a < exp x := by
  have h := abs_le.mp (expTen_error hx)
  have e : exp x = exp (x/16)^16 := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e]
  exact g.trans_le (pow_le_pow_left₀ ha.le (by linarith) 16)

lemma exp16_upper {x b : ℝ} (hx : |x/16| ≤ 0.14)
    (g : (expTen (x/16)+1/10^16)^16 < b) : exp x < b := by
  have h := abs_le.mp (expTen_error hx)
  have e : exp x = exp (x/16)^16 := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le (by linarith) 16) g

lemma peak_bracket {δ u v : ℝ} (hd : 0 ≤ δ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : peakEq δ u < 1) (hb : 1 < peakEq δ v) :
    u < peakOffset δ ∧ peakOffset δ < v := by
  obtain ⟨a,e⟩ := peak_spec hd
  constructor
  · by_contra! j
    exact ha.not_ge (e ▸ (peakEq_mono hd).monotoneOn a.1.le hu j)
  · by_contra! j
    exact hb.not_ge (e ▸ (peakEq_mono hd).monotoneOn hv a.1.le j)

set_option maxHeartbeats 1200000 in
lemma peak_one_bracket : 0.806465994236 < peakOffset 1 ∧ peakOffset 1 < 0.806465994237 := by
  have a : 0.44643297842842 < exp (-0.806465994236) := by
    apply exp16_lower <;> norm_num [expTen]
  have b : exp (-0.806465994237) < 0.44643297842799 := by
    apply exp16_upper <;> norm_num [expTen]
  apply peak_bracket <;> first | positivity | unfold peakEq; linarith

set_option maxHeartbeats 1200000 in
lemma peak_zero_bracket : 1.349976485401 < peakOffset 0 ∧ peakOffset 0 < 1.349976485402 := by
  have a : 0.25924635664833 < exp (-1.349976485401) := by
    apply exp16_lower <;> norm_num [expTen]
  have b : exp (-1.349976485402) < 0.25924635664809 := by
    apply exp16_upper <;> norm_num [expTen]
  apply peak_bracket <;> first | positivity | unfold peakEq; linarith

end RT
