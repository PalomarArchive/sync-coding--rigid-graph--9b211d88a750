module

public import RandomThresholds.RefinedTable

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

/-- The same six entries with K replaced by L + log K. -/
theorem uniform_refinement : ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1,
    RefinedTableWithin n p (107/log n) := by
  filter_upwards [table_order_eventual] with n o
  intro p hp
  rw [show (107:ℝ)/log n = 107*(1/L n) by unfold L; ring]
  exact o.table_rate₂ hp

def slopeF (x : ℝ) := F x * exp (-x)

lemma slopeF_range (x : ℝ) : slopeF x ∈ Set.Icc (0:ℝ) (exp (-1)) := by
  have g := mul_le_mul_of_nonneg_right (add_one_le_exp (exp (-x)-1))
    (exp_pos (-exp (-x))).le
  rw [← exp_add,show exp (-x)-1 + -exp (-x) = -1 by ring] at g
  exact ⟨mul_nonneg (F_unit x).1 (exp_pos _).le,by unfold slopeF F; linarith⟩

lemma slopeF_zero : slopeF 0 = exp (-1) := by simp [slopeF,F]

lemma exp_increment {t : ℝ} (ht : 0 ≤ t) :
    1-exp (-t) ∈ Set.Icc (t-t^2) t := by
  have g := mul_le_mul_of_nonneg_right (add_one_le_exp t) (exp_pos (-t)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at g
  have a := add_one_le_exp (-t)
  exact ⟨by linarith only [g,mul_le_mul_of_nonneg_left a ht],by linarith⟩

/-- Uniform Taylor remainder, including both tails of the transition. -/
theorem RateOrder.F_correction (o : RateOrder n) (D : ℝ) :
    F (D-K n) - F (D-K₂ n) ∈
      Set.Icc (slowRate n*slopeF (D-K n)-2*(1/L n)) (slowRate n*slopeF (D-K n)) := by
  have s := o.slow_pos
  rw [slopeF,F,F,o.intensity]
  set t := exp (-(D-K n))
  have h : 0 < t := exp_pos _
  rw [show -((1+slowRate n)*t) = -t + -(slowRate n*t) by ring,exp_add]
  have g := exp_increment (mul_pos s h).le
  have r := exp_pos (-t)
  have u : t^2*exp (-t) ≤ 2 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have a := pow_div_factorial_le_exp t h.le 2
    norm_num [Nat.factorial] at a
    linarith
  have v := mul_le_mul_of_nonneg_left u (sq_nonneg (slowRate n))
  constructor
  · linarith only [mul_le_mul_of_nonneg_right g.1 r.le,v,o.slow_sq]
  · linarith only [mul_le_mul_of_nonneg_right g.2 r.le]

lemma RateOrder.center_cost (o : RateOrder n) (D : ℝ) :
    |F (D-K n) - F (D-K₂ n)| ≤ slowRate n*exp (-1) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (curveF.mono (sub_le_sub_left o.K_le_K₂ D)))]
  exact (o.F_correction D).2.trans
    (mul_le_mul_of_nonneg_left (slopeF_range _).2 o.slow_pos.le)

end RT
