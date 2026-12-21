module

public import RandomThresholds.PoissonEvents

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {a b p : ℝ}

lemma unit_power_lip (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    |a^k-b^k| ≤ k*|a-b| := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = |(a^k-b^k)*a + b^k*(a-b)| := by rw [pow_succ,pow_succ]; ring_nf
      _ ≤ |(a^k-b^k)*a| + |b^k*(a-b)| := abs_add_le _ _
      _ ≤ k*|a-b| + |a-b| := by
        rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg (pow_nonneg hb.1 k)]
        exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) ha.2).trans ih)
          (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hb.1 hb.2))
      _ = _ := by push_cast; ring

lemma unit_exp_diff (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |p - exp (-(1-p))| ≤ (1-p)^2 := by
  have g := add_one_le_exp (-(1-p))
  rw [abs_of_nonpos (by linarith : p - exp (-(1-p)) ≤ 0)]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (1-p)) (exp_pos (-(1-p))).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  have e := sub_nonneg.mpr hp.2
  apply le_of_mul_le_mul_right _ (show 0 < (1-p)+1 by positivity)
  linarith only [h,pow_nonneg e 3]

lemma endpoint_power_error (hn : 2 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |endpointProb n p - p^(2*n)| ≤ 4*(1-p) := by
  have e := unit_power_lip (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1) hp 4
  rw [one_pow,abs_of_nonneg (sub_nonneg.mpr hp.2)] at e
  norm_num at e
  have a : p^(2*n) = endpointProb n p * p^4 := by
    rw [endpointProb,← pow_add,show 2*(n-2)+4 = 2*n by omega]
  rw [a,← mul_one_sub,abs_mul,abs_of_nonneg (show 0 ≤ endpointProb n p from pow_nonneg hp.1 _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hp.1 hp.2)).trans e

theorem endpoint_error (hn : 2 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |endpointProb n p - exp (-2*(n*(1-p)))| ≤ 4*(1-p) + 2*n*(1-p)^2 := by
  have hb : exp (-(1-p)) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith [hp.2])⟩
  have e := (unit_power_lip hp hb (2*n)).trans
    (mul_le_mul_of_nonneg_left (unit_exp_diff hp) (Nat.cast_nonneg _))
  rw [← exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat,
    show 2*(n:ℝ)*(-(1-p)) = -2*(n*(1-p)) by ring] at e
  exact (abs_sub_le _ (p^(2*n)) _).trans (add_le_add (endpoint_power_error hn hp) e)
end RT
