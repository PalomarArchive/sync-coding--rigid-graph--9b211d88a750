module

public import RandomThresholds.RateScale

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n k : ℕ} {p r x : ℝ} {d : Bool}

lemma small_exponent_bounds (hr : 0 < r) (hs : r ≤ 1/100)
    (h : -2*r^4 ≤ x ∧ x ≤ 3*r^4) :
    1-2*r^4 ≤ exp x ∧ exp x ≤ 1+6*r^4 := by
  have a := pow_le_pow_left₀ hr.le hs 4
  refine ⟨by linarith only [h.1,add_one_le_exp x],?_⟩
  have b := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add,add_neg_cancel,exp_zero] at b
  apply le_of_mul_le_mul_right _ (show 0 < 1-3*r^4 by linarith)
  linarith only [b,mul_le_mul_of_nonneg_left h.2 (exp_pos x).le,
    mul_le_mul_of_nonneg_right a (pow_nonneg hr.le 4),pow_nonneg hr.le 4]

lemma isoTarget_pos (d : Bool) (n : ℕ) (p : ℝ) : 0 < isoTarget d n p := exp_pos _

lemma RateRange.prob_scale (h : RateRange d n p) (hk : k ≤ 3) :
    (1-2*symRate n^4)*isoTarget d n p ≤ n*(1-p)^(b d*(n-k)) ∧
      n*(1-p)^(b d*(n-k)) ≤ (1+6*symRate n^4)*isoTarget d n p := by
  have l := small_exponent_bounds (symRate_pos n) (symRate_small h.large) (h.exponent hk)
  have e : (n:ℝ)*(1-p)^(b d*(n-k)) =
      exp (trialMean d n p + (↑(b d*(n-k)) : ℝ)*log (1-p)) * isoTarget d n p := by
    have hn := h.size
    rw [isoTarget,← exp_add,show trialMean d n p + (↑(b d*(n-k)) : ℝ)*log (1-p)
      + -(trialMean d n p - L n) = L n + (↑(b d*(n-k)) : ℝ)*log (1-p) by ring,
      exp_add,exp_L (by omega),exp_nat_mul,exp_log (sub_pos.mpr h.valid.2)]
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right l.1 (isoTarget_pos _ _ _).le,
    mul_le_mul_of_nonneg_right l.2 (isoTarget_pos _ _ _).le⟩

lemma RateRange.mean_bounds (h : RateRange d n p) :
    isoTarget d n p/2 ≤ meanIso d n p ∧
    |meanIso d n p - isoTarget d n p| ≤ 6*symRate n^4*isoTarget d n p := by
  have g := h.prob_scale (k := 1) (by decide)
  have a := pow_le_pow_left₀ (symRate_pos n).le (symRate_small h.large) 4
  have e := isoTarget_pos d n p
  unfold meanIso isoProb
  rw [abs_le]
  have b := mul_le_mul_of_nonneg_right a e.le
  have c := mul_nonneg (pow_nonneg (symRate_pos n).le 4) e.le
  constructor
  · linarith only [b,g.1,e]
  · constructor <;> linarith only [g,c]

lemma RateRange.ext_bounds (h : RateRange d n p) :
    n*extMass d 0 n p ≤ 2*isoTarget d n p := by
  have a := pow_le_pow_left₀ (symRate_pos n).le (symRate_small h.large) 4
  have e := isoTarget_pos d n p
  have g := (h.prob_scale (k := 2) (by decide)).2
  simp only [extMass,cutoffMass,ite_true]
  linarith only [mul_le_mul_of_nonneg_right a e.le,e,g]

lemma isoTarget_cap (hd : 99/100*L n ≤ trialMean d n p) : isoTarget d n p * symRate n ≤ 1 := by
  rw [isoTarget,symRate,← exp_add,exp_le_one_iff]
  linarith only [hd]

lemma RateRange.star_bound (h : RateRange d n p) (hd : 99/100*L n ≤ trialMean d n p) :
    starCost d 0 n p ≤ symRate n := by
  have a := symRate_pos n
  have e := isoTarget_pos d n p
  have c := isoTarget_cap hd
  have b0 : 0 ≤ extMass d 0 n p := cutoff_nonneg (Set.Ioo_subset_Icc_self h.valid) _ _
  have g : 4*b d*p+2/n ≤ 6*symRate n^4 := by
    rw [show (2:ℝ)/n = 2*(1/(n:ℝ)) by ring]
    linarith only [h.budget.1,h.budget.2.1]
  have u := mul_le_mul g (pow_le_pow_left₀ (by positivity) h.ext_bounds 2)
    (sq_nonneg _) (by positivity)
  apply u.trans
  have v := pow_le_pow_left₀ (mul_pos e a).le c 2
  linarith only [mul_le_mul_of_nonneg_right v (sq_nonneg (symRate n)),
    mul_le_mul_of_nonneg_right (symRate_small h.large) a.le,a]
end RT
