module

public import RandomThresholds.UniformAutProfile

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma poisson_atom_peak {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : 0 < u) :
    poissonMass u k ≤ poissonMass k k := by
  have a : (0:ℝ) < k := by exact_mod_cast hk
  have h := log_le_sub_one_of_pos (div_pos hu a)
  rw [log_div hu.ne' a.ne'] at h
  have g := mul_le_mul_of_nonneg_left h a.le
  rw [mul_sub (k:ℝ) (u/k),mul_div_cancel₀ _ a.ne'] at g
  have e : exp (-u)*u^k ≤ exp (-(k:ℝ))*(k:ℝ)^k := by
    rw [← exp_log hu,← exp_log a,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,
      exp_le_exp,exp_log hu,exp_log a]
    linarith only [g]
  rw [poissonMass,poissonMass,← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right e (by positivity)

theorem aut_core_uniform_upper {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1,
      L n^k * coreAutLaw false n p (· = k.factorial) < poissonMass k k + ε := by
  filter_upwards [uniform_aut_profile hk he] with n o
  intro p hp
  have h := (abs_lt.mp (o p hp)).2
  have g := poisson_atom_peak (k:=k) (by omega) (exp_pos (-(n*(1-p)-K n)))
  linarith only [h,g]

theorem aut_core_peak_window {r : ℕ → ℝ} (hp : Valid r) {k : ℕ} (hk : 2 ≤ k)
    (h : Tendsto (fun n => t r n-K n) atTop (𝓝 (-log k))) :
    Tendsto (fun n => L n^k*coreAutLaw false n (r n) (· = k.factorial)) atTop
      (𝓝 (poissonMass k k)) := by
  have a : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  simpa only [neg_neg,exp_log a] using aut_core_window hp hk h

end RT
