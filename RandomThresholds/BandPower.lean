module

public import RandomThresholds.SmallSetPower

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

theorem RateOrder.image_power (o : RateOrder n) {h : ℕ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hg : Band n p) (hh : 2 ≤ h) (he : 32*exp 1*exp 1 ≤ h)
    (hc : 10*log (L n) ≤ h) (hr : imageRate n ≤ 1/4) :
    prob (edges false n) p (fun u => ¬ThinImage p h u) ≤ symRate n := by
  have r : 0 ≤ imageRate n := by unfold imageRate;positivity
  apply geo_profile hp _ (fun W u => W.card*p < 32 ∧ h*W.card ≤ (u ∩ inside W).card)
  · intro u _ hu
    unfold ThinImage at hu
    push Not at hu
    exact hu
  intro W hw
  rcases le_total (W.card:ℝ) (L n) with v|v
  · apply le_trans _ (o.small_dense_sets hp hg hw v)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact prob_mono _ _ hp fun _ _ g => (Nat.mul_le_mul_right _ hh).trans g.2
  apply le_trans _ (geo_large o v r hr)
  by_cases hs : W.card*p < 32
  · have g := (many_keys hp (inside_sub W) (h*W.card)).trans
      (choose_scaled (Nat.mul_pos (by omega) hw) hp.1)
    rw [Nat.cast_mul,pow_mul] at g
    simp only [hs,true_and]
    apply (mul_le_mul (choose_exp n W.card hw) g (prob_bounds _ _ hp _).1 (by positivity)).trans
    rw [← mul_pow]
    have := hp.1
    exact pow_le_pow_left₀ (by positivity) (image_base hp hs hw hg o.pos (by omega) he hc) _
  · simp [hs,prob,avg,ind,pow_nonneg r]

def bandPower (n : ℕ) := 6*(2^5*localCost n)+2*symRate n +
  blockRate n/(1-blockRate n) + 2*exp (-(n:ℝ))

theorem band_retraction_power : ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Icc (0:ℝ) 1, Band n p →
    prob (edges false n) p (fun u => twoPlus false u ∧ ¬Core (net false u)) ≤ bandPower n ∧
    prob (edges false n) p (fun u => J false u = 0 ∧ ¬Core (Comp (net false u))) ≤ bandPower n := by
  filter_upwards [rate_order_eventual,tinyRate_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    blockRate_zero.eventually (gt_mem_nhds zero_lt_one),
    imageRate_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    color_small,color_top.eventually (eventually_ge_atTop 2),
    color_top.eventually (eventually_ge_atTop (32*exp 1*exp 1))] with n o rt rb ri cs hh he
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
