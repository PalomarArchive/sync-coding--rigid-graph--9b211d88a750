module

public import RandomThresholds.DampedPairs

@[expose] public section
noncomputable section
namespace RT
open Real Finset

variable {n : ℕ} {p a b : ℝ}

lemma power_lip_factor (ha : 0 ≤ a) (hb : a ≤ b) (k : ℕ) :
    |a^k-b^k| ≤ k*|a-b| * b^(k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ha.trans hb
    calc
      _ = |(a^k-b^k)*b + a^k*(a-b)| := by rw [pow_succ,pow_succ]; ring_nf
      _ ≤ |(a^k-b^k)*b| + |a^k*(a-b)| := abs_add_le _ _
      _ ≤ k*|a-b| * b^(k-1)*b + b^k*|a-b| := by
        rw [abs_mul,abs_mul,abs_of_nonneg h,abs_of_nonneg (pow_nonneg ha k)]
        exact add_le_add (mul_le_mul_of_nonneg_right ih h)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hb k) (abs_nonneg _))
      _ = _ := by
        cases k with
        | zero => simp
        | succ k =>
          simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
          ring

lemma exp_power_damp (hq : 0 ≤ a) {m : ℕ} (hm : n ≤ m) :
    exp (-a)^m ≤ exp (-(n*a/2)) := by
  rw [← exp_nat_mul,exp_le_exp]
  have e := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hq
  linarith only [e,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hq]

lemma endpoint_damp (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    endpointProb n p ≤ exp (-(n*(1-p)/2)) ∧
    |endpointProb n p - exp (-2*(n*(1-p)))| ≤
      (4*(1-p)+2*n*(1-p)^2)*exp (-(n*(1-p)/2)) := by
  let m := 2*(n-2)
  let b := exp (-(1-p))
  have hq := sub_nonneg.mpr hp.2
  have hb : b ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hq)⟩
  have pb : p ≤ b := by unfold b; linarith only [add_one_le_exp (-(1-p))]
  have le : n ≤ m-1 := by unfold m; omega
  have lb : b^m ≤ exp (-(n*(1-p)/2)) := exp_power_damp hq (by omega)
  refine ⟨(pow_le_pow_left₀ hp.1 pb m).trans lb,?_⟩
  have h1 : |p^m-b^m| ≤ 2*n*(1-p)^2*exp (-(n*(1-p)/2)) := by
    apply (power_lip_factor hp.1 pb m).trans
    have c : (m:ℝ) ≤ 2*n := by exact_mod_cast (show m ≤ 2*n by unfold m; omega)
    exact mul_le_mul (mul_le_mul c (unit_exp_diff hp) (abs_nonneg _) (by positivity))
      (exp_power_damp hq le) (pow_nonneg hb.1 _) (by positivity)
  have h2 : |b^m-exp (-2*(n*(1-p)))| ≤ 4*(1-p)*exp (-(n*(1-p)/2)) := by
    have e : exp (-2*(n*(1-p))) = b^m*b^4 := by
      rw [← pow_add,show m+4 = 2*n by unfold m; omega]
      unfold b
      rw [← exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat]
      congr 1
      ring
    have g := unit_power_lip (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1) hb 4
    rw [one_pow,abs_of_nonneg (sub_nonneg.mpr hb.2)] at g
    norm_num at g
    rw [e,← mul_one_sub,abs_mul,abs_of_nonneg (pow_nonneg hb.1 m),mul_comm (4*(1-p))]
    exact mul_le_mul lb (g.trans (by linarith)) (abs_nonneg _) (exp_pos _).le
  exact (abs_sub_le _ (b^m) _).trans ((add_le_add h1 h2).trans_eq (by ring))
end RT
