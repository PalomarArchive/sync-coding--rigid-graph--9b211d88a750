module

public import RandomThresholds.RetractionRate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

theorem band_retraction_rates : ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Icc (0:ℝ) 1, Band n p →
    prob (edges false n) p (fun u => twoPlus false u ∧ ¬Core (net false u)) ≤ 1/L n ∧
    prob (edges false n) p (fun u => J false u = 0 ∧ ¬Core (Comp (net false u))) ≤ 1/L n := by
  filter_upwards [eventually_ge_atTop 12,log_top.eventually (eventually_ge_atTop 500),
    tinyRate_zero.eventually (gt_mem_nhds zero_lt_one),
    blockRate_zero.eventually (gt_mem_nhds zero_lt_one),
    imageRate_zero.eventually (gt_mem_nhds zero_lt_one),
    color_small,color_top.eventually (eventually_ge_atTop 1),
    color_top.eventually (eventually_ge_atTop (32*exp 1*exp 1)),
    band_error_scaled.eventually (ge_mem_nhds zero_lt_one)] with n hn hl rt rb ri cs hh he en
  intro p hp h
  change 500 ≤ L n at hl
  change (1:ℝ) ≤ colorParam n at hh
  have l : 0 < L n := by linarith
  have c : 1 ≤ colorParam n := by exact_mod_cast hh
  have a : prob (edges false n) p (fun u => ¬GoodLocal u) ≤
      6*(2^5*localCost n)+tinyRate n/(1-tinyRate n) := by
    apply le_trans _ ((prob_or_le _ hp _ _).trans (add_le_add
      (local_bound (by omega) (by linarith) hp h) (thin_failure_bound (by omega) l hp h rt)))
    exact prob_mono _ _ hp fun _ _ g => not_and_or.mp g
  have b := block_bound hp h hl (sparseBlock n) rb
  have z := block_bound hp h hl (denseBlock n) rb
  have g := cut_failure_bound n hp
  have v := thin_image_bound hp h l c he (color_lower n) ri
  have j := independent_bound hp (by omega) c (cs.trans h.1)
  have bound : bandError n ≤ 1/L n := by rw [le_div_iff₀ l,mul_comm]; exact en
  constructor
  · apply le_trans _ bound
    have step := prob_mono (edges false n) p hp
      (A := fun u => twoPlus false u ∧ ¬ Core (net false u))
      (fun u _ hu => sparse_witness hp.1 c hu)
    apply step.trans
    apply (prob_or_le _ hp _ _).trans
    have t := (prob_or_le _ hp _ _).trans (add_le_add v j)
    have u := (prob_or_le _ hp _ _).trans (add_le_add g t)
    have w := (prob_or_le _ hp _ _).trans (add_le_add b u)
    exact (add_le_add a w).trans_eq (by unfold bandError; ring)
  · apply le_trans _ bound
    apply le_trans _ (((prob_or_le _ hp _ _).trans (add_le_add a z)).trans ?_)
    · apply prob_mono _ _ hp
      intro u _ hu
      exact or_iff_not_imp_left.mpr fun e => dense_noncore hn (not_not.mp e) hu.1 hu.2
    · have iv : 0 ≤ imageRate n/(1-imageRate n) :=
        (prob_bounds _ _ hp _).1.trans v
      unfold bandError
      linarith only [iv,exp_pos (-(n:ℝ))]
end RT
