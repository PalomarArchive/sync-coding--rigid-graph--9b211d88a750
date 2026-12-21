module

public import RandomThresholds.AtomDamping

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateOrder.atom_sparse (o : RateOrder n) (h : p ≤ 1/2)
    {k : ℕ} (hk : k < n) (hv : 0 < k) :
    |L n^k*coreIsoTarget n p (· = k)-atomProfile k (n*(1-p)-K n)| ≤
      atomConstant k*slowRate n := by
  let t := exp (-(n*(1-p)-K n))
  have a : 0 < t := exp_pos _
  have e : t ≤ symRate n := exp_le_exp.mpr (by
    linarith only [o.half_high (p:=1-p) (by linarith),o.loggap,o.pos])
  have y : t^k ≤ symRate n := (pow_le_of_le_one a.le
    (e.trans ((symRate_small o.large).trans (by norm_num))) hv.ne').trans e
  have w : 1 ≤ (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have b : t^k/k.factorial ≤ symRate n := (div_le_self (pow_nonneg a.le _) w).trans y
  have j := o.transition_unit (n*min p (1-p)) (graphShift_mem p).1
  have f := exp_le_one_iff.mpr (neg_nonpos.mpr (isoTarget_pos false n (1-p)).le)
  have d := mul_le_of_le_one_right j.1 f
  have v := mul_le_of_le_one_left (by positivity : 0 ≤ t^k/k.factorial) (d.trans j.2)
  have r := mul_le_of_le_one_left (by positivity : 0 ≤ t^k/k.factorial)
    (exp_le_one_iff.mpr (neg_nonpos.mpr a.le))
  have u : L n*isoTarget false n (1-p) = t := by rw [isoTarget,trial_G,o.t_scale]
  have l := o.sym_le.trans (le_mul_of_one_le_left o.slow_pos.le (show 1 ≤ atomConstant k from
    le_trans (by simp) (atomConstant_large k)))
  rw [coreIsoTarget,ind,ite_eq_right hk.ne',mul_zero,add_zero,poissonEvent_single,poissonMass]
  rw [show ∀ x y : ℝ, L n^k*(x*(exp (-y)*(y^k/k.factorial))) =
    (x*exp (-y))*((L n*y)^k/k.factorial) by intros;rw [mul_pow];ring,u]
  have z := mul_nonneg (mul_nonneg j.1 (exp_pos (-isoTarget false n (1-p))).le)
    (by positivity : 0 ≤ t^k/k.factorial)
  have m := mul_nonneg (exp_pos (-t)).le (by positivity : 0 ≤ t^k/k.factorial)
  unfold atomProfile poissonMass
  unfold t at *
  rw [abs_le]
  constructor <;> linarith only [v,r,b,l,z,m]

lemma RateOrder.atom_uniform (o : RateOrder n) {k : ℕ} (hk : k < n) (hv : 0 < k) (p : ℝ) :
    |L n^k*coreIsoTarget n p (· = k)-atomProfile k (n*(1-p)-K n)| ≤
      atomConstant k*slowRate n := by
  rcases le_or_gt p (1/2) with h|h
  · exact o.atom_sparse h hk hv
  rcases lt_or_ge (n*(1-p)) (99/100*L n) with v|v
  · exact o.atom_early h v hk
  · exact o.atom_late h v hk

end RT
