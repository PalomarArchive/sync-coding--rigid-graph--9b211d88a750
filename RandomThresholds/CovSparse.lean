module

public import RandomThresholds.SmoothTable

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

/-- Covariance of the asymmetry and core indicators, by rigid_iff. -/
def asymCoreCov (d : Bool) (n : ℕ) (p : ℝ) :=
  law d n p Rigid - law d n p Asym * law d n p Core

def covApprox (n : ℕ) (D δ : ℝ) :=
  transition n D δ * (1-A (D-L n))

lemma product_dist_unit {a b x y : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) : |a*b-x*y| ≤ |a-x|+|b-y| := by
  apply (abs_sub_le _ (x*b) _).trans
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_nonneg hx.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb.2)
    (mul_le_of_le_one_left (abs_nonneg _) hx.2)

lemma PowerOrder.cov_dist (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) (d : Bool)
    (u r : ℝ) :
    let a := A (trialMean d n (min p (1-p))-L n)
    |asymCoreCov d n p - (r-a*u)| ≤ |law d n p Rigid-r| + 40*powerCost n +
      |law d n p Core-u| := by
  dsimp only
  unfold asymCoreCov
  rw [sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  have g := asym_uniform_error d o.size o.large hp
  change |law d n p Asym - A (trialMean d n (min p (1-p))-L n)| ≤ 40*symRate n at g
  rw [add_assoc]
  exact add_le_add le_rfl ((product_dist_unit (law_unit d n
    (Set.Ioo_subset_Icc_self hp) Core) (A_unit _)).trans
      (add_le_add (g.trans (by linarith only [power_sym n])) le_rfl))

lemma PowerOrder.cov_sparse (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (d : Bool) (h : p ≤ 1/2) :
    |asymCoreCov d n p - covApprox n (trialMean d n p) 1| ≤ 164*powerCost n := by
  let u := transition n (trialMean d n p) 1
  have a : |law d n p Core-u| ≤ 42*powerCost n := by
    unfold u
    cases d
    · rw [trial_G]
      exact (o.direct_core hp (by linarith)).trans (by linarith only [power_pos n])
    · rw [trial_D]
      exact o.sparse_transfer hp h
  have b : |law d n p Rigid-u| ≤ 82*powerCost n := by
    have j := (law_bounds d n (Set.Ioo_subset_Icc_self hp)).snd
    have k := o.rigid_sparse_gap d hp h
    rw [abs_le] at a ⊢
    constructor <;> linarith only [a.1,a.2,j,k,power_sym n,power_pos n]
  have v := o.cov_dist hp d u u
  dsimp only at v
  rw [min_eq_left (by linarith : p ≤ 1-p),mul_comm (A _),← mul_one_sub] at v
  exact v.trans (by linarith only [a,b])

end RT
