module

public import RandomThresholds.Minimum
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace RT
open Real Finset

/-- Ten-degree Taylor polynomial for small exponential arguments. -/
def expTen (x : ℝ) := 1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720 +
  x^7/5040 + x^8/40320 + x^9/362880 + x^10/3628800

set_option maxHeartbeats 800000 in
lemma expTen_error {x : ℝ} (hx : |x| ≤ 0.14) :
    |exp x - expTen x| ≤ 1 / 10^16 := by
  have h := exp_bound (n := 11) (hx.trans (by norm_num)) (by decide)
  have e : ∑ m ∈ range 11, x ^ m / m.factorial = expTen x := by
    norm_num [sum_range_succ, Nat.factorial, expTen]
  rw [e] at h
  apply h.trans
  grw [hx]
  norm_num [Nat.factorial]

lemma expTen_enclose {x a b : ℝ} (hx : |x| ≤ 0.14)
    (ha : a + 1/10^16 < expTen x) (hb : expTen x < b - 1/10^16) :
    a < exp x ∧ exp x < b := by
  have h := abs_le.mp (expTen_error hx)
  constructor <;> linarith

lemma exp_one_certificate :
    2.718281828459045235 < exp 1 ∧ exp 1 < 2.718281828459045236 := by
  have h := abs_le.mp exp_one_near_20
  constructor <;> linarith

lemma exp_neg_two_enclose {x a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : |2 - 2*x| ≤ 0.14)
    (h₁ : a * 2.718281828459045236^2 + 1/10^16 < expTen (2-2*x))
    (h₂ : expTen (2-2*x) < b * 2.718281828459045235^2 - 1/10^16) :
    a < exp (-2*x) ∧ exp (-2*x) < b := by
  obtain ⟨lo,hi⟩ := expTen_enclose hx h₁ h₂
  have e : exp (-2*x) = exp (2-2*x) / (exp 1)^2 := by
    rw [sq, ← exp_add, ← exp_sub]
    congr 1
    ring
  rw [e,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  obtain ⟨l,u⟩ := exp_one_certificate
  constructor
  · exact lt_trans (by gcongr) lo
  · exact lt_trans hi (by gcongr)

lemma exp_left_certificate :
    0.11833685363016 < exp (-2*1.067110014815) ∧
    exp (-2*1.067110014815) < 0.11833685363017 := by
  apply exp_neg_two_enclose <;> norm_num [expTen]

lemma exp_right_certificate :
    0.11833685362992 < exp (-2*1.067110014816) ∧
    exp (-2*1.067110014816) < 0.11833685362994 := by
  apply exp_neg_two_enclose <;> norm_num [expTen]

lemma exp_unit_certificate :
    0.13533528323661 < exp (-2*1) ∧ exp (-2*1) < 0.13533528323662 := by
  apply exp_neg_two_enclose <;> norm_num [expTen]
end RT
