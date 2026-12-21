module

public import RandomThresholds.FirstFactorial

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {P : ℕ → Prop} {k : ℕ}

lemma RateOrder.first_profile (o : RateOrder n) (g : FirstFactorial P k) (D : ℝ) :
    |L n^k*(transition n D 1 * poissonEvent (exp (-(D-L n))) (fun j => P j.factorial)) -
      atomProfile k (D-K n)| ≤ 2*(atomConstant k*slowRate n) := by
  have e := o.first_sandwich g D
  dsimp only at e
  have b := o.weighted_atom k D
  have f := exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos (-(D-L n))).le)
  have a := (mul_le_of_le_one_right (abs_nonneg _) f).trans b
  rw [← abs_of_pos (exp_pos (-exp (-(D-L n)))),← abs_mul,abs_le] at a
  rw [abs_le] at b ⊢
  constructor
  · linarith only [a.1,o.damping_loss D k,e.1]
  · linarith only [b.1,b.2,e.2]

def deficitCost (k n : ℕ) := 311*(L n^k*powerCost n) + 2*(atomConstant k*slowRate n)

lemma deficitCost_zero (k : ℕ) : Tendsto (deficitCost k) atTop (𝓝 0) := by
  have a := ((powerCost_log k).const_mul 311).add ((slowRate_zero.const_mul
    (atomConstant k)).const_mul 2)
  simp only [mul_zero,add_zero] at a
  exact a

theorem LargeSize.deficit_profile (h : LargeSize n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (g : SmallOrders n P) (b : FirstFactorial P k) (hk : 2 ≤ k) (d : Bool) :
    |L n^k * orderDeficit d n p P - atomProfile k (trialMean d n p-K n)| ≤
      deficitCost k n := by
  have a := mul_le_mul_of_nonneg_left (h.deficit_approx hp g (b.nontrivial hk) d)
    (pow_nonneg h.positive.le k)
  rw [← abs_of_nonneg (pow_nonneg h.positive.le k),← abs_mul,mul_sub] at a
  have t := h.rate.first_profile b (trialMean d n p)
  apply ((abs_sub_le _ _ _).trans (add_le_add a t)).trans
  unfold deficitCost
  rw [abs_of_nonneg (pow_nonneg h.positive.le k)]
  exact le_of_eq (by ring)

end RT
