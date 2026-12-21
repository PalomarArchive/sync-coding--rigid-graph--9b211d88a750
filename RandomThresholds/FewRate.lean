module

public import RandomThresholds.IsolateRate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma poisson_few (a : ℝ) : poissonEvent a (· ≤ 1) = (1+a)*exp (-a) := by
  unfold poissonEvent
  rw [tsum_eq_sum (s := range 2)]
  · norm_num [sum_range_succ,poissonMass,ind]
    ring
  intro k hk
  rw [mem_range] at hk
  simp [ind,show ¬k ≤ 1 by omega]

lemma RateRange.tv_target (h : RateRange d n p) (hd : 99/100*L n ≤ trialMean d n p)
    (P : ℕ → Prop) :
    |law d n p (fun R => P (NumIsolates R)) - poissonEvent (isoTarget d n p) P| ≤
      2*symRate n := by
  obtain ⟨a,e⟩ := h.mean_bounds
  have t := isoTarget_pos d n p
  have u := poissonEvent_lip (le_trans (by positivity) a) t.le P
  have b := isoTarget_cap hd
  have s := symRate_pos n
  have g : 6*symRate n^4*isoTarget d n p ≤ symRate n := by
    have r := pow_le_pow_left₀ s.le (symRate_small h.large) 2
    linarith only [mul_le_mul_of_nonneg_right b (pow_nonneg s.le 3),
      mul_le_mul_of_nonneg_right r s.le,s]
  have hn := h.size
  have l := isolate_tv d (by omega : 2 ≤ n) (Set.Ioo_subset_Icc_self h.valid) P
  rw [two_mul]
  exact (abs_sub_le _ (poissonEvent (meanIso d n p) P) _).trans
    (add_le_add (l.trans (h.star_bound hd)) (u.trans (e.trans g)))

lemma RateRange.few_error (h : RateRange d n p) (hd : 99/100*L n ≤ trialMean d n p) :
    |law d n p FewIsolates - A (trialMean d n p-L n)| ≤ 2*symRate n := by
  have e := h.tv_target hd (· ≤ 1)
  rw [poisson_few] at e
  have g : law d n p (fun R => NumIsolates R ≤ 1) = law d n p FewIsolates := by
    apply prob_congr
    intro u _
    dsimp only
    rw [iso_num_net,few_iff]
  rw [g] at e
  exact e

lemma sym_rate_four (hl : 1000000 ≤ L n) : symRate n^4 ≤ symRate n :=
  pow_le_of_le_one (symRate_pos n).le ((symRate_small hl).trans (by norm_num)) (by decide)

lemma correction_inverse {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) (1/2)) :
    ((1-p)^2)⁻¹ - 1 ≤ 8*p := by
  have a : 1/4 ≤ (1-p)^2 := by nlinarith [hp.2]
  rw [sub_le_iff_le_add,← one_div,div_le_iff₀ (by linarith : 0 < (1-p)^2)]
  linarith only [mul_le_mul_of_nonneg_left a hp.1,sq_nonneg p]

lemma small_isoTarget (hd : trialMean d n p ≤ 99/100*L n) :
    1 ≤ isoTarget d n p * symRate n := by
  rw [isoTarget,symRate,← exp_add,one_le_exp_iff]
  linarith

lemma RateRange.few_below_rate (h : RateRange d n p) (hd : trialMean d n p ≤ 99/100*L n) :
    law d n p FewIsolates ≤ 40*symRate n := by
  have a := isoTarget_pos d n p
  have b := small_isoTarget hd
  have r := symRate_pos n
  have c := h.mean_bounds.1
  have hm : 0 < meanIso d n p := by linarith
  have j : 2 ≤ meanIso d n p := by
    linarith only [b,c,mul_le_mul_of_nonneg_left (symRate_small h.large) a.le]
  have e : (meanIso d n p)⁻¹ ≤ 2*symRate n := by
    rw [← one_div,div_le_iff₀ hm]
    linarith only [b,mul_le_mul_of_nonneg_right c r.le]
  apply (small_count_bound d h.valid FewIsolates hm ?_).trans
  · have v := correction_inverse (show p ∈ Set.Icc (0:ℝ) (1/2) from ⟨h.valid.1.le,h.p_small.2⟩)
    linarith only [v,e,h.p_small.1,sym_rate_four h.large]
  intro u hu
  rw [count_cast]
  have f : (isoNumber d u:ℝ) ≤ 1 := by exact_mod_cast few_iff.mp hu
  linarith

lemma A_below_rate (hd : trialMean d n p ≤ 99/100*L n) :
    A (trialMean d n p-L n) ≤ 3*symRate n := by
  let a := isoTarget d n p
  have ha : 0 < a := isoTarget_pos _ _ _
  have c : 1 ≤ a * symRate n := small_isoTarget hd
  have e := pow_div_factorial_le_exp a ha.le 2
  norm_num [Nat.factorial] at e
  change (1+a)*exp (-a) ≤ _
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_left _ ha
  linarith only [e,mul_le_mul_of_nonneg_right c (exp_pos a).le,add_one_le_exp a]
end RT
