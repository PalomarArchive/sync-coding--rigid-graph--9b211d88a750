module

public import RandomThresholds.ExplicitBudget

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma LargeSize.tiny_rate (h : LargeSize n) : tinyRate n ≤ 1/4 := by
  have a := pow_le_pow_left₀ (exp_pos 1).le (show exp 1 ≤ 3 by linarith [exp_one_lt_d9]) 3
  have b : L n ≤ L n^8 := le_self_pow₀ (by linarith [h.high]) (by decide)
  rw [tinyRate,div_le_iff₀ (pow_pos h.positive _)]
  linarith only [a,b,h.high]

lemma LargeSize.image_rate (h : LargeSize n) : imageRate n ≤ 1/4 := by
  have a := pow_le_pow_left₀ (exp_pos 1).le (show exp 1 ≤ 3 by linarith [exp_one_lt_d9]) 3
  rw [← exp_nat_mul] at a
  norm_num at a
  have b : L n ≤ L n^6 := le_self_pow₀ (by linarith [h.high]) (by decide)
  rw [imageRate,div_le_iff₀ (pow_pos h.positive _)]
  linarith only [a,b,h.high]

lemma LargeSize.color (h : LargeSize n) : 64*(colorParam n:ℝ)^2 ≤ 4*L n/5 := by
  have g : (colorParam n:ℝ) ≤ 11*log (L n) := by
    unfold colorParam
    linarith only [h.ll,Nat.ceil_lt_add_one (show 0 ≤ 10*log (L n) by linarith [h.ll])]
  linarith only [h.ll_square,h.high,pow_le_pow_left₀ (Nat.cast_nonneg _) g 2]

theorem LargeSize.band (z₀ : LargeSize n) : ∀ p ∈ Set.Icc (0:ℝ) 1, Band n p →
    prob (edges false n) p (fun u => twoPlus false u ∧ ¬Core (net false u)) ≤ bandPower n ∧
    prob (edges false n) p (fun u => J false u = 0 ∧ ¬Core (Comp (net false u))) ≤ bandPower n := by
  have o := z₀.rate
  have rt := z₀.tiny_rate
  have rb : blockRate n < 1 := by linarith [z₀.half]
  have ri := z₀.image_rate
  have cs := z₀.color
  have hh : (2:ℝ) ≤ colorParam n := by linarith only [color_lower n,z₀.ll]
  have he : 32*exp 1*exp 1 ≤ colorParam n := by
    have e := pow_le_pow_left₀ (exp_pos 1).le (show exp 1 ≤ 11/4 by linarith [exp_one_lt_d9]) 2
    linarith only [color_lower n,z₀.ll,e]
  intro p hp h
  have hn := o.size
  have hl : 500 ≤ L n := by linarith only [o.large]
  change (2:ℝ) ≤ colorParam n at hh
  have c : 2 ≤ colorParam n := by exact_mod_cast hh
  have a : prob (edges false n) p (fun u => ¬GoodLocal u) ≤
      6*(2^5*localCost n)+symRate n := by
    apply le_trans _ ((prob_or_le _ hp _ _).trans (add_le_add
      (local_bound (by omega) (by linarith) hp h) (o.thin_power hp h rt)))
    exact prob_mono _ _ hp fun _ _ g => not_and_or.mp g
  have b := block_bound hp h hl (sparseBlock n) rb
  have z := block_bound hp h hl (denseBlock n) rb
  have g := cut_failure_bound n hp
  have v := o.image_power hp h c he (color_lower n) ri
  have j := independent_bound hp (by omega) (show 1 ≤ colorParam n by omega) (cs.trans h.1)
  constructor
  · have step := prob_mono (edges false n) p hp
      (A := fun u => twoPlus false u ∧ ¬ Core (net false u))
      (fun u _ hu => sparse_witness hp.1 (by omega : 1 ≤ colorParam n) hu)
    apply step.trans
    apply (prob_or_le _ hp _ _).trans
    have t := (prob_or_le _ hp _ _).trans (add_le_add v j)
    have u := (prob_or_le _ hp _ _).trans (add_le_add g t)
    have w := (prob_or_le _ hp _ _).trans (add_le_add b u)
    exact (add_le_add a w).trans_eq (by unfold bandPower; ring)
  · apply le_trans _ (((prob_or_le _ hp _ _).trans (add_le_add a z)).trans ?_)
    · apply prob_mono _ _ hp
      intro u _ hu
      exact or_iff_not_imp_left.mpr fun e => dense_noncore (by omega) (not_not.mp e) hu.1 hu.2
    · unfold bandPower
      linarith only [symRate_pos n,exp_pos (-(n:ℝ))]

end RT

