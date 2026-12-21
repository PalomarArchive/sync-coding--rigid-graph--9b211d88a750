module

public import RandomThresholds.LeafRateScale

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma lowMean_eq (d : Bool) (n : ℕ) (p : ℝ) :
    lowMean d n p = meanIso d n p + leafMean d n p := by
  unfold lowMean lowMass meanIso isoProb leafMean
  ring

lemma RateRange.mean_sandwich (h : RateRange d n p) (hn : RateOrder n) :
    (trialMean d n p-2)*isoTarget d n p ≤ leafMean d n p ∧
    leafMean d n p ≤ lowMean d n p ∧
    lowMean d n p ≤ (trialMean d n p+3)*isoTarget d n p := by
  have sl := symRate_small hn.large
  have e := sym_rate_four hn.large
  have a := isoTarget_pos d n p
  have f : 6*trialMean d n p * symRate n^4 ≤ 1 := by
    have l := mul_le_mul_of_nonneg_right h.trial_upper (pow_nonneg (symRate_pos n).le 4)
    have c : L n ≤ L n^3 := le_self_pow₀ (by linarith [hn.large]) (by decide)
    have g := mul_le_mul c e (pow_nonneg (symRate_pos n).le 4) (by linarith [hn.large])
    linarith only [hn.tiny,l,g]
  have t := h.leaf_multipliers
  have b0 : 0 ≤ b d*p := mul_nonneg (Nat.cast_nonneg _) h.valid.1.le
  have m : trialMean d n p - 2 ≤ (trialMean d n p - RT.b d*p)*(1-2*symRate n^4) := by
    linarith only [f,b0,h.budget.2.1,e,sl,mul_nonneg b0 (pow_nonneg (symRate_pos n).le 4)]
  have u : trialMean d n p * (1+6*symRate n^4) ≤ trialMean d n p + 1 := by linarith only [f]
  have v : meanIso d n p ≤ 2*isoTarget d n p := by
    have q := (h.prob_scale (k := 1) (by decide)).2
    exact q.trans (mul_le_mul_of_nonneg_right (by linarith only [sl,e]) a.le)
  rw [lowMean_eq]
  refine ⟨?_,le_add_of_nonneg_left (by linarith only [h.mean_bounds.1,a]),?_⟩
  · linarith only [t.1,mul_le_mul_of_nonneg_right m a.le]
  · linarith only [t.2,v,mul_le_mul_of_nonneg_right u a.le]

lemma RateRange.leaf_star_bound (h : RateRange d n p) (hn : RateOrder n)
    (hd : 99/100*L n ≤ trialMean d n p) :
    starCost d 1 n p ≤ 1/L n := by
  have a := symRate_pos n
  have e := isoTarget_pos d n p
  have c := isoTarget_cap hd
  have b0 : 0 ≤ extMass d 1 n p := cutoff_nonneg (Set.Ioo_subset_Icc_self h.valid) _ _
  have g : 4*b d*p+2/n ≤ 6*symRate n^4 := by
    rw [show (2:ℝ)/n = 2*(1/(n:ℝ)) by ring]
    linarith only [h.budget.1,h.budget.2.1]
  have u := mul_le_mul g (pow_le_pow_left₀ (by positivity) h.exterior_low 2)
    (sq_nonneg _) (by positivity)
  have v := pow_le_pow_left₀ (mul_pos e a).le c 2
  apply u.trans
  rw [le_div_iff₀ hn.pos]
  have l := hn.pos
  have r := mul_le_mul_of_nonneg_right v
    (show 0 ≤ L n^3 * symRate n^2 by positivity)
  have s := mul_le_mul_of_nonneg_left (symRate_small hn.large)
    (show 0 ≤ L n^3*symRate n by positivity)
  linarith only [r,s,hn.tiny]
end RT
