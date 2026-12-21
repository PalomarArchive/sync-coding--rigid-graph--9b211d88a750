module

public import RandomThresholds.ProxyProfile

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateOrder.sparse_leaves_rate (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hd : trialMean false n p ≤ 99/100*L n) :
    prob (edges false n) p (fun u => J false u = 0) - (1-p)^(n.choose 2) ≤
      88*symRate n := by
  have c := Set.Ioo_subset_Icc_self hp
  have h := o.low_range hp hd
  have h0 := o.hn
  have u := symRate_pos n
  have l := symRate_small o.large
  have v := hp.1
  by_cases j : (n:ℝ)^2*p ≤ 1/symRate n
  · apply (no_leaf_empty_bound n c).2.trans
    rw [le_div_iff₀ u] at j
    have g := pow_le_pow_left₀ (by positivity) j 2
    have k := h.budget.1
    rw [div_le_iff₀ h0] at k
    have y : (n:ℝ)^3*p^2 ≤ symRate n^2 := by
      apply le_of_mul_le_mul_right _ (mul_pos h0 (pow_pos u 2))
      linarith only [g,k]
    nlinarith
  push Not at j
  have ip : ((n:ℝ)^2*p)⁻¹ ≤ symRate n := by
    rw [← one_div,div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ u] at j
    linarith
  have ps := h.p_small.1.trans (sym_rate_four o.large)
  have cor : leafCorr false n p ≤ 1+10*symRate n := by
    simp only [leafCorr,b,Bool.false_eq_true,↓reduceIte,pow_one]
    rw [div_le_iff₀ (sub_pos.mpr hp.2)]
    linarith only [ip,ps,mul_le_mul_of_nonneg_left h.p_small.2 u.le]
  have low : (1/symRate n)/12 ≤ leafMean false n p := by
    apply le_trans _ h.leaf_lower
    by_cases a : trialMean false n p ≤ 1
    · have e : (n:ℝ) ≤ 3*isoTarget false n p := by
        have f : (n:ℝ) = exp (trialMean false n p)*isoTarget false n p := by
          rw [isoTarget,← exp_add,show ∀ x y : ℝ, x + -(x-y) = y by intros;ring,
            exp_L (by have := o.size; omega)]
        exact f.le.trans (mul_le_mul_of_nonneg_right
          ((exp_le_exp.mpr a).trans (by linarith [Real.exp_one_lt_d9]))
          (isoTarget_pos _ _ _).le)
      have g := mul_le_mul_of_nonneg_left e (mul_pos h0 v).le
      rw [trial_G]
      linarith only [g,j]
    · have r := (div_le_iff₀ u).mpr (small_isoTarget hd)
      linarith only [r,isoTarget_pos false n p,mul_le_mul_of_nonneg_right (le_of_not_ge a) (isoTarget_pos false n p).le]
  have m := lt_of_lt_of_le (by positivity) low
  have g := count_chebyshev _ c _ m (leaf_mean false n p)
    (leaf_second false (by have := o.size;omega) hp) (fun u => J false u = 0)
    (by intro u hu; simp [hu,m.le])
  have w : (leafMean false n p)⁻¹ ≤ 12*symRate n := by
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by positivity) low).trans (le_of_eq (by field_simp))
  linarith only [g,cor,w,u,pow_nonneg (sub_nonneg.mpr hp.2.le) (n.choose 2)]

lemma RateOrder.core_small_rate (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hd : trialMean d n p ≤ 99/100*L n) :
    law d n p Core ≤ 40*symRate n := by
  apply le_trans _ ((o.low_range hp hd).few_below_rate hd)
  exact prob_mono _ _ (Set.Ioo_subset_Icc_self hp)
    (fun _ _ hc i _ hi _ => (core_no_iso o.order2 net_loop hc i hi).elim)

end RT
