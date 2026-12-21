module

public import RandomThresholds.ErrorScales

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateRange.exterior_low (h : RateRange d n p) :
    n*extMass d 1 n p ≤ 100*L n*isoTarget d n p := by
  have hn := h.size
  have q := sub_nonneg.mpr h.valid.2.le
  have hp := h.valid.1
  have a := isoTarget_pos d n p
  have bd : (n:ℝ)*(1-p)^(b d*(n-2)-1) ≤ 2*isoTarget d n p := by
    have c : b d*(n-3) ≤ b d*(n-2)-1 := by cases d <;> norm_num [RT.b] <;> omega
    have u := pow_le_pow_of_le_one q (sub_le_self _ hp.le) c
    apply le_trans (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg n))
    apply (h.prob_scale (k := 3) (by decide)).2.trans
    apply mul_le_mul_of_nonneg_right _ a.le
    linarith only [pow_le_pow_left₀ (symRate_pos n).le (symRate_small h.large) 4]
  have c : ((b d*(n-2):ℕ):ℝ)*p ≤ 48*L n := by
    have l := (Nat.cast_le (α := ℝ)).mpr (Nat.mul_le_mul_left (b d) (Nat.sub_le n 2))
    have g := mul_le_mul_of_nonneg_right l hp.le
    rw [Nat.cast_mul (b d) n] at g
    linarith only [g,h.small,mul_le_mul_of_nonneg_right (b_range d).2
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp.le)]
  have e := mul_le_mul c bd (by positivity) (by linarith only [h.large])
  have f : (n:ℝ)*(1-p)^(b d*(n-2)) ≤ 2*isoTarget d n p := h.ext_bounds
  simp only [extMass,cutoffMass,one_ne_zero,ite_false,lowMass,oneMass]
  linarith only [f,e,mul_le_mul_of_nonneg_right h.large a.le,a]

lemma RateRange.leaf_multipliers (h : RateRange d n p) :
    (trialMean d n p - b d*p)*((1-2*symRate n^4)*isoTarget d n p) ≤ leafMean d n p ∧
    leafMean d n p ≤ trialMean d n p*((1+6*symRate n^4)*isoTarget d n p) := by
  have hn := h.size
  have hp := h.valid.1
  have q := sub_nonneg.mpr h.valid.2.le
  have e : (↑(b d*(n-1)):ℝ)*p = trialMean d n p - b d*p := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,trialMean]
    ring
  let m := b d*(n-1)
  have c : b d*(n-2) ≤ m-1 := by unfold m; cases d <;> norm_num [b] <;> omega
  have l := (h.prob_scale (k := 1) (by decide)).1.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one q (sub_le_self _ hp.le) (Nat.sub_le m 1))
      (Nat.cast_nonneg (α := ℝ) n))
  have u := (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one q (sub_le_self _ hp.le) c)
    (Nat.cast_nonneg (α := ℝ) n)).trans (h.prob_scale (k := 2) (by decide)).2
  have r : (m:ℝ)*p ≤ trialMean d n p := e.trans_le (sub_le_self _ (by positivity))
  have a := mul_le_mul_of_nonneg_left l (show 0 ≤ (m:ℝ)*p by positivity)
  have g := mul_le_mul r u (by positivity) (by unfold trialMean; positivity)
  change _ ≤ (n:ℝ)*(m*p*(1-p)^(m-1)) ∧ (n:ℝ)*(m*p*(1-p)^(m-1)) ≤ _
  rw [← e]
  unfold m at *
  constructor <;> linarith only [a,g]

lemma RateRange.trial_upper (h : RateRange d n p) : trialMean d n p ≤ 48*L n := by
  unfold trialMean
  linarith only [h.small,mul_le_mul_of_nonneg_right (b_range d).2
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h.valid.1.le)]

lemma RateRange.leaf_lower (h : RateRange d n p) :
    trialMean d n p/4*isoTarget d n p ≤ leafMean d n p := by
  have a : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := h.size; omega)
  have e := mul_le_mul_of_nonneg_right a (mul_nonneg (Nat.cast_nonneg (α := ℝ) (b d)) h.valid.1.le)
  have g : trialMean d n p/2 ≤ trialMean d n p - b d*p := by unfold trialMean; linarith
  have v : 1/2 ≤ 1-2*symRate n^4 := by
    linarith only [pow_le_pow_left₀ (symRate_pos n).le (symRate_small h.large) 4]
  have t : 0 ≤ trialMean d n p := by unfold trialMean; have := h.valid.1; positivity
  apply le_trans _ h.leaf_multipliers.1
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (isoTarget_pos d n p).le
  exact le_trans (le_of_eq (by ring)) (mul_le_mul g v (by norm_num) (by linarith))
end RT
