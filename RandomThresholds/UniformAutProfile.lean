module

public import RandomThresholds.AtomUniform

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

def atomError (k n : ℕ) := 179*(L n^k*powerCost n)+atomConstant k*slowRate n

lemma atomError_zero (k : ℕ) : Tendsto (atomError k) atTop (𝓝 0) := by
  have v := ((powerCost_log k).const_mul 179).add (slowRate_zero.const_mul (atomConstant k))
  rw [mul_zero,mul_zero,zero_add] at v
  exact v

lemma RateOrder.scaled_atom (o : RateOrder n) {k : ℕ} (hk : k < n) (hv : 0 < k)
    {f : ℝ} (e : |f-coreIsoTarget n p (· = k)| ≤ 179*powerCost n) :
    |L n^k*f-atomProfile k (n*(1-p)-K n)| ≤ atomError k n := by
  have b := mul_le_mul_of_nonneg_left e (pow_nonneg o.pos.le k)
  rw [← abs_of_nonneg (pow_nonneg o.pos.le k),← abs_mul,mul_sub,
    abs_of_nonneg (pow_nonneg o.pos.le k)] at b
  exact ((abs_sub_le _ _ _).trans (add_le_add b (o.atom_uniform hk hv p))).trans_eq
    (by unfold atomError;ring)

theorem uniform_universal_profile {k : ℕ} (hk : 0 < k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1,
      |L n^k*coreIsoLaw n p (· = k)-poissonMass (exp (-(n*(1-p)-K n))) k| < ε := by
  filter_upwards [power_order_eventual,eventually_gt_atTop k,
    (atomError_zero k).eventually (gt_mem_nhds he)] with n o h e
  intro p hp
  exact (o.scaled_atom h hk ((o.coreIso hp (· = k)).trans
    (by linarith only [power_pos n]))).trans_lt e

theorem uniform_aut_profile {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1,
      |L n^k*coreAutLaw false n p (· = k.factorial) -
        poissonMass (exp (-(n*(1-p)-K n))) k| < ε := by
  filter_upwards [power_order_eventual,eventually_gt_atTop k,
    (atomError_zero k).eventually (gt_mem_nhds he)] with n o h e
  intro p hp
  have v := o.coreAut hp (· = k.factorial)
  simp only [factorial_eq_iff_high hk] at v
  exact (o.scaled_atom h (by omega) v).trans_lt e

end RT
