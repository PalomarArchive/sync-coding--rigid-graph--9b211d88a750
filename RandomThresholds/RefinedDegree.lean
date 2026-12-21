module

public import RandomThresholds.RefinedWindow

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateRange.window_pair₂ (h : RateRange d n p) (o : RateOrder n)
    (hd : 99/100*L n ≤ trialMean d n p) :
    |prob (edges d n) p (twoPlus d) - F (trialMean d n p-K₂ n)| ≤ 11*(1/L n) ∧
    |prob (edges d n) p (fun u => J d u = 0) - F (trialMean d n p-K₂ n)| ≤ 11*(1/L n) := by
  have g := h.leaf_star_bound o hd
  have a := h.mean_sandwich o
  have hn : 2 ≤ n := by have := o.size; omega
  have c := Set.Ioo_subset_Icc_self h.valid
  have v := (twoPlus_error d hn c).trans g
  have w := leaf_tv d hn c (fun k => k = 0)
  rw [poissonEvent_zero] at w
  constructor
  · have r := o.refined_window hd (a.1.trans a.2.1) a.2.2
    exact (abs_sub_le _ _ _).trans ((add_le_add v r).trans (le_of_eq (by ring)))
  · have r := o.refined_window hd a.1 (a.2.1.trans a.2.2)
    exact (abs_sub_le _ _ _).trans ((add_le_add (w.trans g) r).trans (le_of_eq (by ring)))

lemma RateOrder.sparse_leaves₂ (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hd : trialMean false n p ≤ 99/100*L n) :
    prob (edges false n) p (fun u => J false u = 0) - (1-p)^(n.choose 2) ≤
      64*(1/L n) := by
  have c := Set.Ioo_subset_Icc_self hp
  have h := o.low_range hp hd
  have h0 := o.hn
  have l := o.large
  have u := o.pos
  have v := hp.1
  by_cases j : (n:ℝ)^2*p ≤ L n^2
  · apply (no_leaf_empty_bound n c).2.trans
    have g := pow_le_pow_left₀ (by positivity) j 2
    have y : (n:ℝ)^3*p^2 ≤ 1/L n := by
      have r := (mul_le_mul_of_nonneg_left o.inv (pow_nonneg u.le 5)).trans
        (o.pow (by decide : 5 ≤ 8))
      rw [← mul_div_assoc,mul_one,div_le_iff₀ h0,one_mul] at r
      rw [le_div_iff₀ u]
      apply le_of_mul_le_mul_right _ h0
      linarith only [mul_le_mul_of_nonneg_right g u.le,r]
    linarith only [y,o.residual_pos]
  push Not at j
  have ip : ((n:ℝ)^2*p)⁻¹ ≤ 1/L n := by
    rw [← one_div]
    exact one_div_le_one_div_of_le u (by nlinarith)
  have ps := ((h.p_small.1.trans (sym_rate_four o.large)).trans o.small)
  have cor : leafCorr false n p ≤ 1+10*(1/L n) := by
    simp only [leafCorr,b,Bool.false_eq_true,↓reduceIte,pow_one]
    rw [div_le_iff₀ (sub_pos.mpr hp.2)]
    linarith only [ip,ps,mul_le_mul_of_nonneg_left h.p_small.2 (one_div_pos.mpr u).le]
  have low : L n/4 ≤ leafMean false n p := by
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
      simp [trialMean,b]
      nlinarith
    · have g := mul_le_mul_of_nonneg_left o.small (isoTarget_pos false n p).le
      rw [← mul_div_assoc,mul_one] at g
      have r := (le_div_iff₀ u).mp ((small_isoTarget hd).trans g)
      linarith only [r,mul_le_mul_of_nonneg_right (le_of_not_ge a) (isoTarget_pos false n p).le]
  have m := lt_of_lt_of_le (by positivity) low
  have g := count_chebyshev _ c _ m (leaf_mean false n p)
    (leaf_second false (by have := o.size;omega) hp) (fun u => J false u = 0)
    (by intro u hu; simp [hu,m.le])
  have w : (leafMean false n p)⁻¹ ≤ 4*(1/L n) := by
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by positivity) low).trans (le_of_eq (by ring))
  linarith only [g,cor,w,o.residual_pos,pow_nonneg (sub_nonneg.mpr hp.2.le) (n.choose 2)]

lemma RateOrder.degree_pair₂ (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hd : 99/100*L n ≤ trialMean d n p) :
    |prob (edges d n) p (twoPlus d) - F (trialMean d n p-K₂ n)| ≤ 11*(1/L n) ∧
    |prob (edges d n) p (fun u => J d u = 0) - F (trialMean d n p-K₂ n)| ≤ 11*(1/L n) := by
  rcases le_total (n*p) (24*L n) with h|h
  · exact RateRange.window_pair₂ ⟨o.size,o.large,hp,h⟩ o hd
  have c := Set.Ioo_subset_Icc_self hp
  have f := o.F₂_tail (D:=trialMean d n p) (by linarith [trial_lower d n c.1,o.pos])
  have a := (F_unit (trialMean d n p-K₂ n)).2
  have b := twoPlus_markov d n c
  have r := o.high_degree d c h
  have g : prob (edges d n) p (twoPlus d) ≤ prob (edges d n) p (fun u => J d u = 0) :=
    prob_mono _ _ c fun _ _ hu => (twoPlus_iff.mp hu).1
  have w := (prob_bounds (edges d n) _ c (fun u => J d u = 0)).2
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [f,a,b,r,g,w,o.inv,o.small,o.residual_pos]

lemma RateOrder.core_small₂ (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hd : trialMean d n p ≤ 99/100*L n) :
    law d n p Core ≤ 40*(1/L n) := by
  have a : law d n p Core ≤ law d n p FewIsolates :=
    prob_mono _ _ (Set.Ioo_subset_Icc_self hp)
      (fun _ _ hc i _ hi _ => (core_no_iso o.order2 net_loop hc i hi).elim)
  linarith only [a,(o.low_range hp hd).few_below_rate hd,o.small]

end RT
