module

public import RandomThresholds.CountApproximation

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p a b : ℝ}

/-- Poisson probability of any subset of the natural numbers. -/
def poissonEvent (a : ℝ) (P : ℕ → Prop) := ∑' k, ind (P k) * poissonMass a k

lemma poisson_total (a : ℝ) : HasSum (poissonMass a) 1 := by
  have h : HasSum (fun j : ℕ => a^j / j.factorial) (exp a) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have g := h.mul_left (exp (-a))
  rw [← exp_add,neg_add_cancel,exp_zero] at g
  exact g

lemma poissonCut_limit (ha : 0 ≤ a) (P : ℕ → Prop) :
    Tendsto (fun m => poissonCut m P a) atTop (𝓝 (poissonEvent a P)) := by
  have s : Summable (fun k => ind (P k) * poissonMass a k) := by
    apply Summable.of_nonneg_of_le _ _ (poisson_total a).summable
    · intro k
      unfold ind poissonMass
      split <;> positivity
    · intro k
      unfold ind poissonMass
      split
      · rw [one_mul]
      · rw [zero_mul]
        positivity
  exact s.hasSum.tendsto_sum_nat

theorem poissonEvent_lip (ha : 0 ≤ a) (hb : 0 ≤ b) (P : ℕ → Prop) :
    |poissonEvent a P - poissonEvent b P| ≤ |a-b| :=
  le_of_tendsto ((poissonCut_limit ha P).sub (poissonCut_limit hb P)).abs
    (Eventually.of_forall fun m => poissonCut_lip m P ha hb)

lemma poissonEvent_single (a : ℝ) (r : ℕ) :
    poissonEvent a (fun k => k = r) = poissonMass a r := by
  simp [poissonEvent,ind]

lemma poissonEvent_zero (a : ℝ) : poissonEvent a (fun k => k = 0) = exp (-a) := by
  rw [poissonEvent_single]
  simp [poissonMass]

lemma pairProb_bounds (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ pairProb n p ∧ pairProb n p ≤ (1-p)^2 := by
  have e : endpointProb n p ≤ 1 := pow_le_one₀ hp.1 hp.2
  have g : 0 ≤ endpointProb n p := pow_nonneg hp.1 _
  unfold pairProb
  constructor
  · exact mul_nonneg (sq_nonneg _) (by nlinarith)
  · exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sq_nonneg (1-endpointProb n p)])

def pairMean (n : ℕ) (p : ℝ) := (n.choose 2:ℝ)*pairProb n p

/-- Uniform over events, hence a total variation bound with the exact finite mean. -/
theorem bad_pair_tv_exact (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) (P : ℕ → Prop) :
    |law true n p (fun R => P (Z R)) - poissonEvent (pairMean n p) P| ≤
      (n.choose 2:ℝ)*pairStepCost n p := by
  have ha : 0 ≤ pairMean n p := mul_nonneg (Nat.cast_nonneg _) (pairProb_bounds n hp).1
  apply le_of_tendsto ((tendsto_const_nhds (x := law true n p (fun R => P (Z R)))).sub
    (poissonCut_limit ha P)).abs
  filter_upwards [eventually_gt_atTop (edges false n).card] with m hm
  have g := pair_poisson_cut hp (Subset.refl (edges false n)) m hm P
  rw [edges_G] at g
  exact g
end RT
