module

public import RandomThresholds.AutProfileBound

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {k : ℕ} {x y : ℝ}

/-- Logarithmic loss of the Poisson coefficient, as a function of offset error. -/
def atomLoss (x : ℝ) := exp (-x) - 1 + x

lemma atomLoss_nonneg (x : ℝ) : 0 ≤ atomLoss x := by
  unfold atomLoss
  linarith only [add_one_le_exp (-x)]

lemma atomLoss_pos (h : x ≠ 0) : 0 < atomLoss x := by
  unfold atomLoss
  linarith only [add_one_lt_exp (neg_ne_zero.mpr h)]

lemma atomLoss_mono (a : 0 ≤ x) (h : x ≤ y) : atomLoss x ≤ atomLoss y := by
  have b := mul_le_mul_of_nonneg_left (add_one_le_exp (-y+x)) (exp_pos (-x)).le
  rw [← exp_add,show -x+(-y+x) = -y by ring] at b
  have c := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr a)) (sub_nonneg.mpr h)
  unfold atomLoss
  linarith only [b,c]

lemma atomLoss_anti (a : y ≤ 0) (h : x ≤ y) : atomLoss y ≤ atomLoss x := by
  have b := mul_le_mul_of_nonneg_left (add_one_le_exp (-x+y)) (exp_pos (-y)).le
  rw [← exp_add,show -y+(-x+y) = -x by ring] at b
  have c := mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr (neg_nonneg.mpr a)) (sub_nonneg.mpr h)
  unfold atomLoss
  linarith only [b,c]

theorem atom_deficit_identity (hk : 0 < k) (x : ℝ) :
    atomProfile k x = poissonMass k k * exp (-(k:ℝ)*atomLoss (x+log k)) := by
  have a : (0:ℝ) < k := by exact_mod_cast hk
  have e : (k:ℝ)*exp (-(x+log k)) = exp (-x) := by
    rw [neg_add,exp_add,exp_neg (log _),exp_log a]
    field_simp
  rw [atomLoss,show -(k:ℝ)*(exp (-(x+log k))-1+(x+log k)) =
      -exp (-x)+(k:ℝ)-(k:ℝ)*x-(k:ℝ)*log k by linarith only [e]]
  unfold atomProfile poissonMass
  rw [← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div]
  congr 1
  rw [← exp_nat_mul,show (k:ℝ)^k=exp ((k:ℝ)*log k) by rw [exp_nat_mul,exp_log a],
    ← exp_add,← exp_add,← exp_add]
  congr 1
  ring

theorem atomProfile_gap (hk : 0 < k) {ε : ℝ} (he : 0 < ε)
    (h : ε ≤ |x+log k|) :
    atomProfile k x ≤ poissonMass k k *
      exp (-(k:ℝ)*min (atomLoss ε) (atomLoss (-ε))) := by
  rw [atom_deficit_identity hk]
  apply mul_le_mul_of_nonneg_left _ (by unfold poissonMass;positivity)
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (by simp)
  rcases le_abs.mp h with a|a
  · exact (min_le_left _ _).trans (atomLoss_mono he.le a)
  · exact (min_le_right _ _).trans (atomLoss_anti (neg_nonpos.mpr he.le) (by linarith))

end RT
