module

public import RandomThresholds.AbsolutePeak

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateOrder.tiny4 (o : RateOrder n) : 100000*L n^4*symRate n ≤ 1 := by
  have e := o.pow (by decide : 5 ≤ 8)
  linarith only [e,mul_le_mul_of_nonneg_right o.large
    (mul_nonneg (pow_nonneg o.pos.le 4) (symRate_pos n).le),symRate_pos n]

lemma RateRange.star_precise (h : RateRange d n p) (o : RateOrder n)
    (hd : 99/100*L n ≤ trialMean d n p) :
    starCost d 1 n p ≤ 1/L n^2 := by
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
  rw [le_div_iff₀ (pow_pos o.pos 2)]
  have r := mul_le_mul_of_nonneg_right v (show 0 ≤ L n^4 * symRate n^2 by positivity)
  have s := mul_le_mul_of_nonneg_left (symRate_small o.large)
    (show 0 ≤ L n^4*symRate n by positivity)
  linarith only [r,s,o.tiny4]

lemma RateRange.mean_precise (h : RateRange d n p) (o : RateOrder n)
    (hd : 99/100*L n ≤ trialMean d n p) :
    |leafMean d n p - trialMean d n p*isoTarget d n p| ≤ 1/L n^2 ∧
    |lowMean d n p - (trialMean d n p+1)*isoTarget d n p| ≤ 1/L n^2 := by
  have s := symRate_pos n
  have e := isoTarget_pos d n p
  have l := o.pos
  have g : 400*L n*symRate n^4*isoTarget d n p ≤ 1/L n^2 := by
    have a := mul_le_mul_of_nonneg_right (isoTarget_cap hd)
      (show 0 ≤ L n^3*symRate n^3 by positivity)
    have b := mul_le_mul_of_nonneg_left (show symRate n^3 ≤ symRate n from
      pow_le_of_le_one s.le (by linarith [symRate_small o.large]) (by decide))
      (pow_nonneg l.le 3)
    rw [le_div_iff₀ (by positivity)]
    linarith only [a,b,o.tiny]
  have r := h.leaf_multipliers
  have m := abs_le.mp h.mean_bounds.2
  have v := mul_le_mul_of_nonneg_right h.trial_upper
    (mul_pos (pow_pos s 4) e).le
  have w := mul_le_mul_of_nonneg_right o.large (mul_pos (pow_pos s 4) e).le
  have y := mul_le_mul_of_nonneg_right h.budget.2.1 e.le
  have a := h.valid.1
  have z : 0 ≤ b d*p*symRate n^4*isoTarget d n p := by positivity
  have k : 0 < symRate n^4*isoTarget d n p := by positivity
  rw [lowMean_eq]
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [g,r.1,r.2,m.1,m.2,v,w,y,z,k]

end RT
