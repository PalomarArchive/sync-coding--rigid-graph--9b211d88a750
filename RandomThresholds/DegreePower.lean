module

public import RandomThresholds.StarPower

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateRange.mean_power (h : RateRange d n p) (o : RateOrder n)
    (hd : 99/100*L n ≤ trialMean d n p) :
    |leafMean d n p - trialMean d n p*isoTarget d n p| ≤ symRate n^2 ∧
    |lowMean d n p - (trialMean d n p+1)*isoTarget d n p| ≤ symRate n^2 := by
  have s := symRate_pos n
  have e := isoTarget_pos d n p
  have l := o.pos
  have g : 400*L n*symRate n^4*isoTarget d n p ≤ symRate n^2 := by
    have a := mul_le_mul_of_nonneg_right (isoTarget_cap hd)
      (show 0 ≤ L n*symRate n^3 by positivity)
    have b := mul_le_mul_of_nonneg_right o.tiny1 (sq_nonneg (symRate n))
    linarith only [a,b,sq_nonneg (symRate n)]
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

lemma RateRange.power_pair (h : RateRange d n p) (o : RateOrder n)
    (hd : 99/100*L n ≤ trialMean d n p) :
    |prob (edges d n) p (twoPlus d) - proxy n (trialMean d n p) 1| ≤ 12*symRate n^2 ∧
    |prob (edges d n) p (fun u => J d u = 0) - proxy n (trialMean d n p) 0| ≤ 12*symRate n^2 := by
  have c := Set.Ioo_subset_Icc_self h.valid
  have a := h.star_power o hd
  have m := h.mean_power o hd
  have t : 0 < trialMean d n p := by linarith only [hd,o.pos]
  have g : 0 ≤ leafMean d n p := (mul_nonneg (div_nonneg t.le (by norm_num))
    (isoTarget_pos _ _ _).le).trans h.leaf_lower
  have v := leaf_tv d o.order2 c (fun k => k = 0)
  rw [poissonEvent_zero] at v
  have z := g.trans (h.mean_sandwich o).2.1
  unfold proxy
  rw [add_zero,show 12*symRate n^2 = 2*(6*symRate n^2) by ring]
  have y : symRate n^2 ≤ 6*symRate n^2 := by linarith only [sq_nonneg (symRate n)]
  exact ⟨exp_proxy_cost z (by positivity) ((twoPlus_error d o.order2 c).trans a) (m.2.trans y),
    exp_proxy_cost g (by positivity) (v.trans a) (m.1.trans y)⟩

lemma RateRange.mean_iso_power (h : RateRange d n p) (o : RateOrder n)
    (hd : 99/100*L n ≤ trialMean d n p) :
    |meanIso d n p - isoTarget d n p| ≤ symRate n^2 ∧
    0 ≤ meanIso d n p ∧ meanIso d n p * symRate n ≤ 2 := by
  have s := symRate_pos n
  have a := symRate_small o.large
  have t := isoTarget_cap hd
  have y := isoTarget_pos d n p
  have g : |meanIso d n p - isoTarget d n p| ≤ symRate n^2 := by
    apply h.mean_bounds.2.trans
    linarith only [mul_le_mul_of_nonneg_right t (pow_nonneg s.le 3),
      mul_le_mul_of_nonneg_right a (sq_nonneg (symRate n)),sq_nonneg (symRate n)]
  refine ⟨g,by linarith only [h.mean_bounds.1,y],?_⟩
  have b := pow_le_pow_left₀ s.le a 3
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mp g).2 s.le,t,b]

end RT
