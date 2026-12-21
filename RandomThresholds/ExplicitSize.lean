module

public import RandomThresholds.AtomPeakIff

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

/-- One numerical condition for the finite-order estimates. -/
def LargeSize (n : ℕ) := 1000000000000 ≤ L n

lemma LargeSize.high (h : LargeSize n) : 1000000000000 ≤ L n := h

lemma LargeSize.positive (h : LargeSize n) : 0 < L n := by linarith [h.high]

lemma LargeSize.size (h : LargeSize n) : 100 ≤ n := by
  by_cases nn : n = 0
  · subst n
    norm_num [LargeSize,L] at h
  have v := log_le_sub_one_of_pos (show (0:ℝ) < n by positivity)
  have a := h.high
  unfold L at a
  exact_mod_cast (show (100:ℝ) ≤ n by linarith)

lemma LargeSize.ll (h : LargeSize n) : 25 ≤ log (L n) := by
  rw [← exp_le_exp,exp_log h.positive]
  have a := pow_le_pow_left₀ (exp_pos 1).le
    (show exp 1 ≤ 11/4 by linarith [Real.exp_one_lt_d9]) 25
  rw [← exp_nat_mul] at a
  norm_num at a
  linarith [h.high]

lemma LargeSize.ll_square (h : LargeSize n) : 10000*log (L n)^2 ≤ L n := by
  have a := h.ll
  have b := pow_div_factorial_le_exp (log (L n)/2) (by linarith) 6
  norm_num [Nat.factorial] at b
  have c := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 25) a 5
  have e : 100 * log (L n) ≤ exp (log (L n)/2) := by
    linarith only [mul_le_mul_of_nonneg_right c (by linarith : 0 ≤ log (L n)),b,a]
  have v := pow_le_pow_left₀ (by linarith : 0 ≤ 100*log (L n)) e 2
  rw [sq (exp _),← exp_add,add_halves,exp_log h.positive] at v
  linarith only [v]

lemma LargeSize.ratio (h : LargeSize n) : 100000000*log (L n) ≤ L n := by
  by_contra! bad
  have t := mul_lt_mul_of_pos_right bad h.positive
  have u := mul_le_mul_of_nonneg_left bad.le (h.positive.trans bad).le
  linarith only [t,mul_le_mul_of_nonneg_right h.high h.positive.le,h.ll_square,u]

end RT
