module

public import RandomThresholds.GraphDistance

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma uniform_power_accuracy (hn : 2 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |p^n-exp (-(n*(1-p)))| ≤ 8/(n:ℝ) := by
  have a : p ≤ exp (-(1-p)) := by linarith only [add_one_le_exp (-(1-p))]
  have b := sub_nonneg.mpr hp.2
  have g := power_lip_factor hp.1 a n
  rw [← exp_nat_mul,mul_neg] at g
  have v : exp (-(1-p))^(n-1) ≤ exp (-(n*(1-p)/2)) := by
    rw [← exp_nat_mul,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,exp_le_exp]
    have u : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_right u b]
  apply (g.trans (mul_le_mul (mul_le_mul_of_nonneg_left (unit_exp_diff hp) (Nat.cast_nonneg _))
    v (by positivity) (by positivity))).trans
  have e := pow_div_factorial_le_exp (n*(1-p)/2) (by positivity) 2
  norm_num [Nat.factorial] at e
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith only [e]

lemma complete_power_accuracy (hn : 3 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |p^(n.choose 2) - exp (-((n:ℝ)^2*(1-p)/2))| ≤ 10/(n:ℝ) := by
  have a : (3:ℝ) ≤ n := by exact_mod_cast hn
  have y : (n:ℝ) ≤ n.choose 2 := by rw [Nat.cast_choose_two];nlinarith
  have t : n ≤ n.choose 2 := by exact_mod_cast y
  have b := sub_nonneg.mpr hp.2
  have g := (uniform_power_accuracy (n:=n.choose 2) (by omega) hp).trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) y)
  apply (abs_sub_le _ _ _).trans
  apply (add_le_add g (exp_negative_diff _ _)).trans
  rw [Nat.cast_choose_two]
  have v : (n:ℝ)*(n-1)/2*(1-p) ≤ (n:ℝ)^2*(1-p)/2 := by
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) b]
  rw [min_eq_left v,abs_of_nonpos (sub_nonpos.mpr v)]
  have e := add_one_le_exp ((n:ℝ)*(n-1)/2*(1-p))
  have z : (n:ℝ)^2 ≤ 2*((n:ℝ)*(n-1)) := by nlinarith
  rw [exp_neg,← div_eq_mul_inv,← le_sub_iff_add_le',show (10:ℝ)/n-8/n = 2/n by ring,
    div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith only [e,mul_le_mul_of_nonneg_right z b]

end RT
