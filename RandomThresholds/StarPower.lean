module

public import RandomThresholds.DeletionLaw

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateOrder.six (o : RateOrder n) : 1/(n:ℝ) ≤ symRate n^6 := by
  rw [← exp_log_inv (by have := o.order2;omega),symRate,← exp_nat_mul,exp_le_exp]
  norm_num
  linarith only [o.pos]

lemma RateOrder.tiny1 (o : RateOrder n) : 100000*L n*symRate n ≤ 1 := by
  have a := o.pow (by decide : 2 ≤ 8)
  linarith only [a,mul_le_mul_of_nonneg_right o.large (mul_pos o.pos (symRate_pos n)).le,
    mul_pos o.pos (symRate_pos n)]

lemma RateRange.six (h : RateRange d n p) (o : RateOrder n) : b d*p ≤ symRate n^6 := by
  have s := symRate_pos n
  have k : 1/(n:ℝ) ≤ symRate n^7 := by
    rw [← exp_log_inv (by have := o.order2;omega),symRate,← exp_nat_mul,exp_le_exp]
    norm_num
    linarith only [o.pos]
  have a : b d*p = trialMean d n p*(1/(n:ℝ)) := by
    have := o.hn
    rw [trialMean];field_simp
  rw [a]
  apply (mul_le_mul h.trial_upper k (by positivity) (by linarith only [o.pos])).trans
  linarith only [mul_le_mul_of_nonneg_right o.tiny1 (pow_nonneg s.le 6),pow_pos s 6]

lemma RateRange.ext_scaled (h : RateRange d n p) (o : RateOrder n)
    (hd : 99/100*L n ≤ trialMean d n p) :
    symRate n^2*(n*extMass d 1 n p) ≤ 1 := by
  have s := symRate_pos n
  have g := mul_le_mul_of_nonneg_left h.exterior_low (sq_nonneg (symRate n))
  have a := mul_le_mul_of_nonneg_right (isoTarget_cap hd) (mul_pos o.pos s).le
  linarith only [g,a,o.tiny1]

lemma RateRange.star_power (h : RateRange d n p) (o : RateOrder n)
    (hd : 99/100*L n ≤ trialMean d n p) :
    starCost d 1 n p ≤ 6*symRate n^2 := by
  have a : 0 ≤ extMass d 1 n p := cutoff_nonneg (Set.Ioo_subset_Icc_self h.valid) _ _
  have g := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (h.ext_scaled o hd) 2)
    (sq_nonneg (symRate n))
  have y : 4*b d*p+2/n ≤ 6*symRate n^6 := by
    rw [show (2:ℝ)/n = 2*(1/(n:ℝ)) by ring]
    linarith only [h.six o,o.six]
  rw [starCost]
  apply (mul_le_mul_of_nonneg_right y (sq_nonneg _)).trans
  linarith only [g]

lemma RateRange.delete_rate (h : RateRange d n p) (o : RateOrder n)
    (hd : 99/100*L n ≤ trialMean d n p) (i : Fin n) :
    |prob (edges d n) p (deletedGood d i) - prob (edges d n) p (twoPlus d)| ≤ symRate n^4 := by
  have c := Set.Ioo_subset_Icc_self h.valid
  have t (j : Fin n) : prob (edges d n) p (degreeFlag d (· ≤ 1) j) =
      lowMass (b d*(n-1)) p := by
    unfold degreeFlag hits
    simp only [prob_low p (star_sub d j),star_card]
  have w := (flag_bounds o.order2 c (le_refl 1) (fun _ he => he) t).2
  have a : 0 ≤ extMass d 1 n p := cutoff_nonneg c _ _
  have g := mul_le_mul_of_nonneg_left (h.ext_scaled o hd) (show 0 ≤ symRate n^4 by positivity)
  have y := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) a
  have b := mul_le_mul_of_nonneg_right o.six y
  rw [show 1/(n:ℝ)*(n*extMass d 1 n p) = extMass d 1 n p by have := o.hn; field_simp] at b
  rw [abs_le]
  constructor
  · linarith only [g,mul_le_mul_of_nonneg_right (h.six o) y,deleted_lower d i c]
  · linarith only [g,b,w,deleted_upper d i c]

end RT
