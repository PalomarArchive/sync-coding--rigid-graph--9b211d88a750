module

public import RandomThresholds.UniformEndpoint

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {a : ℝ} {k : ℕ}

/-- Exponential tilting for the lower quarter of the Poisson distribution. -/
lemma poisson_quarter_point (ha : 0 ≤ a) (hk : 4*(k:ℝ) ≤ a) :
    poissonMass a k ≤ exp (-(a/4)) * poissonMass (a * exp (-1)) k := by
  have v : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  have g : exp (-a) ≤ exp (-(a/4)) * exp (-(a*exp (-1))) * exp (-1)^k := by
    rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left v ha,hk]
  unfold poissonMass
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ a^k/k.factorial)).trans
  exact le_of_eq (by ring)

lemma poisson_quarter (ha : 0 ≤ a) {P : ℕ → Prop} (hp : ∀ k, P k → 4*(k:ℝ) ≤ a) :
    poissonEvent a P ≤ exp (-(a/4)) := by
  have z := (poisson_total (a * exp (-1))).mul_left (exp (-(a/4)))
  rw [mul_one] at z
  apply le_of_tendsto_of_tendsto (poissonCut_limit ha P) z.tendsto_sum_nat
  apply Eventually.of_forall
  intro m
  apply sum_le_sum
  intro k _
  by_cases h : P k
  · simpa [ind,h] using poisson_quarter_point ha (hp k h)
  · simp only [ind,ite_eq_right h,zero_mul]
    unfold poissonMass
    positivity

end RT
