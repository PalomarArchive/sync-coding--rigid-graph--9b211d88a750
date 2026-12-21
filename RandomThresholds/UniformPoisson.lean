module

public import RandomThresholds.DampedApproximation
public import RandomThresholds.TaylorBounds

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p t : ℝ}

lemma damped_power (ht : 0 ≤ t) (k : ℕ) (hk : 0 < k) :
    t^k * exp (-(t/2)) ≤ (3*k/4 : ℝ)^k := by
  have a : 0 < (k:ℝ) := by exact_mod_cast hk
  have e : (8:ℝ)/3 ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have g : t ≤ (3*k/4)*exp (t/(2*k)) := by
    have h : t / (2*k) ≤ exp (t/(2*k)-1) := by
      linarith only [add_one_le_exp (t/(2*k)-1)]
    have c := mul_le_mul e h (by positivity) (exp_pos _).le
    rw [← exp_add,show 1+(t/(2*k)-1) = t/(2*k) by ring] at c
    have l := mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ) ≤ 3*k/4)
    exact le_trans (le_of_eq (by field_simp; ring)) l
  have h := pow_le_pow_left₀ ht g k
  rw [mul_pow,← exp_nat_mul,show (k:ℝ)*(t/(2*k)) = t/2 by field_simp] at h
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  exact h

lemma damped_cost_uniform (ht : 0 ≤ t) : dampedCost t ≤ 25400 := by
  unfold dampedCost
  have a := damped_power ht 2 (by decide)
  have b := damped_power ht 3 (by decide)
  have c := damped_power ht 4 (by decide)
  have d := damped_power ht 5 (by decide)
  norm_num only [Nat.cast_ofNat] at a b c d
  linarith only [a,b,c,d]

/-- Uniform total variation rate. No restriction on nq is needed. -/
theorem bad_pair_tv_uniform (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) (P : ℕ → Prop) :
    |law true n p (fun R => P (Z R)) - poissonEvent (mu (n*(1-p))) P| ≤ 25400/(n:ℝ) :=
  (damped_tv hn hp P).trans (div_le_div_of_nonneg_right
    (damped_cost_uniform (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp.2)))
    (Nat.cast_nonneg _))

theorem no_bad_rate (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |law true n p NoBad - Dcore (n*(1-p))| ≤ 25400/(n:ℝ) := by
  have e := bad_pair_tv_uniform hn hp (fun k => k = 0)
  rw [poissonEvent_zero] at e
  simp_rw [← no_bad_iff_zero] at e
  exact e

theorem bad_pair_tv_limit {p : ℕ → ℝ} {c : ℝ} (hp : Valid p)
    (hc : Tendsto (RT.t p) atTop (𝓝 c)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ P : ℕ → Prop,
      |law true n (p n) (fun R => P (Z R)) - poissonEvent (mu c) P| < ε := by
  have pos (n) : 0 ≤ RT.t p n := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hp.closed n).2)
  have h : 0 ≤ c := ge_of_tendsto hc (Eventually.of_forall pos)
  have a := (tendsto_const_nhds (x := (25400:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have b := a.add (((mu_cont.tendsto c).comp hc).sub (tendsto_const_nhds (x := mu c))).abs
  rw [sub_self,abs_zero,zero_add] at b
  filter_upwards [eventually_ge_atTop 8,b.eventually (gt_mem_nhds he)] with n hn g
  intro P
  exact lt_of_le_of_lt ((abs_sub_le _ (poissonEvent (mu (RT.t p n)) P) _).trans
    (add_le_add (bad_pair_tv_uniform hn (hp.closed n) P)
      (poissonEvent_lip (mu_nonneg (pos n)) (mu_nonneg h) P))) g
end RT
