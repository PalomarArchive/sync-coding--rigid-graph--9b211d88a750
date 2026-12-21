module

public import RandomThresholds.MeanError

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ}

def couplingCost (t : ℝ) := 9*t^4+16*t^5
def poissonCost (t : ℝ) := t^2/2+4*t^3+11*t^4+16*t^5
def denseCost (t : ℝ) := t^2/2+4*t^3+14*t^4+17*t^5

lemma pair_cost_bound (hn : 2 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (n.choose 2:ℝ)*pairStepCost n p ≤ couplingCost (n*(1-p))/n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hq := sub_nonneg.mpr hp.2
  have c : (n.choose 2:ℝ) ≤ (n:ℝ)^2/2 := by rw [Nat.cast_choose_two]; linarith
  obtain ⟨l,r⟩ := pairProb_bounds n hp
  have a : (pairProb n p)^2 ≤ n*(1-p)^4 := by
    apply (pow_le_pow_left₀ l r 2).trans
    rw [← pow_mul]
    exact le_mul_of_one_le_left (by positivity) hn'
  have g : pairStepCost n p ≤ 18*n*(1-p)^4+32*(n:ℝ)^2*(1-p)^5 := by
    unfold pairStepCost interaction
    rw [show (4:ℕ)+1 = 5 by decide]
    linarith only [a]
  apply (mul_le_mul c g (by unfold pairStepCost interaction; positivity) (by positivity)).trans
  exact le_of_eq (by unfold couplingCost; field_simp; ring)

/-- Explicit total variation estimate for the number of obstructing missing digons.
The right-hand side depends only on n and t = n(1-p), not on the event. -/
theorem bad_pair_tv (hn : 2 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) (P : ℕ → Prop) :
    |law true n p (fun R => P (Z R)) - poissonEvent (mu (n*(1-p))) P| ≤
      poissonCost (n*(1-p))/n := by
  have a := (bad_pair_tv_exact n hp P).trans (pair_cost_bound hn hp)
  have b : 0 ≤ pairMean n p := mul_nonneg (Nat.cast_nonneg _) (pairProb_bounds n hp).1
  have d := mu_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hp.2))
  have e := (poissonEvent_lip b d P).trans (pair_mean_error hn hp)
  apply (abs_sub_le _ (poissonEvent (pairMean n p) P) _).trans
  apply (add_le_add a e).trans
  exact le_of_eq (by unfold couplingCost meanCost poissonCost; ring)

theorem bad_pair_zero_error (hn : 2 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |law true n p NoBad - Dcore (n*(1-p))| ≤ poissonCost (n*(1-p))/n := by
  have e := bad_pair_tv hn hp (fun k => k = 0)
  rw [poissonEvent_zero] at e
  simp_rw [← no_bad_iff_zero] at e
  exact e

lemma core_digon_distance (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |law true n p Core - law true n p NoBad| ≤
      3*(n:ℝ)^3*(1-p)^4 + (n:ℝ)^4*(1-p)^5 := by
  apply le_trans _ (digon_error n hp)
  exact event_difference hp _ _ _ (fun _ h => not_not.mp h)

/-- Finite-n dense directed core error, including the endpoint p=1. -/
theorem dense_core_error (hn : 2 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |law true n p Core - Dcore (n*(1-p))| ≤ denseCost (n*(1-p))/n := by
  apply (abs_sub_le _ (law true n p NoBad) _).trans
  apply (add_le_add (core_digon_distance n hp) (bad_pair_zero_error hn hp)).trans
  exact le_of_eq (by unfold denseCost poissonCost; field_simp; ring)
end RT
