module

public import RandomThresholds.FewRate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateRange.weight (h : RateRange d n p) :
    p*(weightScale n)^2 ≤ 1/100 := by
  have hn := h.size
  have g := h.large
  have a := pow_div_factorial_le_exp (L n/3) (by linarith) 2
  norm_num [Nat.factorial] at a
  have b : 2400*L n ≤ exp (L n/3) := by nlinarith only [a,g]
  apply le_of_mul_le_mul_right _ (exp_pos (L n/3))
  have e : weightScale n^2 * exp (L n/3) = n := by
    rw [weightScale,sq,← exp_add,← exp_add,
      show L n/3+L n/3+L n/3 = L n by ring,exp_L (by omega)]
  rw [mul_assoc,e]
  linarith only [b,h.small]

lemma small_sym_error (hn : 100 ≤ n) (hl : 1000000 ≤ L n) :
    exp (-(n:ℝ)) + exp (-(L n/100))/(1-exp (-(L n/100))) ≤ 3*symRate n := by
  have h : L n ≤ (n:ℝ)-1 := log_le_sub_one_of_pos (by positivity)
  have a : exp (-(n:ℝ)) ≤ symRate n := exp_le_exp.mpr (by linarith)
  have z := symRate_pos n
  have b := symRate_small hl
  have g : symRate n/(1-symRate n) ≤ 2*symRate n := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  exact (add_le_add a g).trans_eq (by ring)

lemma RateRange.residual (h : RateRange d n p) (hd : 99/100*L n ≤ trialMean d n p) :
    law d n p ResidualSym ≤ 3*symRate n :=
  (sparse_residual_bound d (Set.Ioo_subset_Icc_self h.valid) h.size
    (by linarith only [h.large]) hd h.weight).trans (small_sym_error h.size h.large)

lemma RateRange.asym_error (h : RateRange d n p) :
    |law d n p Asym - A (trialMean d n p-L n)| ≤ 40*symRate n := by
  have hp := Set.Ioo_subset_Icc_self h.valid
  have g := symRate_pos n
  rw [abs_le]
  rcases le_total (99/100*L n) (trialMean d n p) with e|e
  · have a := abs_le.mp (h.few_error e)
    have b := h.residual e
    have c : 0 ≤ law d n p ResidualSym := (prob_bounds _ _ hp _).1
    rw [residual_probability] at b c
    constructor <;> linarith only [a,b,c,g]
  · have a : 0 ≤ law d n p Asym := (prob_bounds _ _ hp _).1
    have b : law d n p Asym ≤ law d n p FewIsolates :=
      prob_mono _ _ hp (fun _ _ => asym_few)
    constructor
    · linarith only [a,A_below_rate e,g]
    · linarith only [b,h.few_below_rate e,curveA.pos (trialMean d n p-L n)]

lemma symRate_inv (hn : 0 < n) (hl : 1000000 ≤ L n) : 1/(n:ℝ) ≤ symRate n := by
  rw [← exp_log_inv hn]
  exact exp_le_exp.mpr (by linarith)

lemma A_above_error {x : ℝ} : 1-A x ≤ exp (-x) := by
  have a := add_one_le_exp (-exp (-x))
  unfold A F
  linarith only [a,mul_pos (exp_pos (-x)) (exp_pos (-exp (-x)))]

lemma large_asym_error (d : Bool) (hn : 100 ≤ n) (hl : 1000000 ≤ L n)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (hs : p ≤ 1/2) (hd : 24*L n ≤ n*p) :
    |law d n p Asym - A (trialMean d n p-L n)| ≤ 40*symRate n := by
  have hc := Set.Ioo_subset_Icc_self hp
  have a := symRate_inv (by omega) hl
  have b := symRate_pos n
  have g : 6*L n ≤ n*p*(1-p) := by
    have u := mul_le_mul_of_nonneg_left hs (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp.1.le)
    linarith only [u,hd,hl]
  have c := (central_asym_bound d hc (by omega) g).trans (geo_error_bound (by omega))
  change prob (edges d n) p (fun u => ¬Asym (net d u)) ≤ _ at c
  rw [prob_not] at c
  change 1-law d n p Asym ≤ _ at c
  have l : L n ≤ trialMean d n p-L n := by
    unfold trialMean
    linarith only [hd,hl,mul_le_mul_of_nonneg_right (b_range d).1
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp.1.le)]
  have v := A_above_error.trans (exp_le_exp.mpr (neg_le_neg l))
  rw [exp_log_inv (by omega)] at v
  have w : law d n p Asym ≤ 1 := (prob_bounds _ _ hc _).2
  rw [abs_le]
  have f : 2/(n:ℝ) ≤ 2*symRate n := by rw [show (2:ℝ)/n = 2*(1/(n:ℝ)) by ring]; gcongr
  constructor
  · linarith only [c,f,b,curveA.lt (trialMean d n p-L n)]
  · linarith only [v,w,a,b]

theorem asym_uniform_error (d : Bool) (hn : 100 ≤ n) (hl : 1000000 ≤ L n)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law d n p Asym - A (b d*n*min p (1-p)-L n)| ≤ 40*symRate n := by
  have e : law d n p Asym = law d n (min p (1-p)) Asym := by
    rcases le_total p (1-p) with e|e
    · rw [min_eq_left e]
    · rw [min_eq_right e,← law_asym_flip]
  rw [e]
  have a : min p (1-p) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨lt_min hp.1 (sub_pos.mpr hp.2),lt_of_le_of_lt (min_le_left _ _) hp.2⟩
  have g : min p (1-p) ≤ 1/2 := by
    linarith only [min_le_left p (1-p),min_le_right p (1-p)]
  rcases le_total (n*min p (1-p)) (24*L n) with l|l
  · exact RateRange.asym_error (d := d) ⟨hn,hl,a,l⟩
  · exact large_asym_error d hn hl a g l
end RT
