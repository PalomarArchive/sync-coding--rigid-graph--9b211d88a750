module

public import RandomThresholds.IndependentBound

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n h : ℕ} {p : ℝ} {W : Finset (Fin n)}

def imageRate (n : ℕ) := exp 3 / L n^6

lemma imageRate_zero : Tendsto imageRate atTop (𝓝 0) := by
  have g := (log_top.inv_tendsto_atTop.pow 6).const_mul (exp 3)
  unfold imageRate
  simpa [div_eq_mul_inv] using g

lemma image_base_aux (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : W.card*p < 32) (hw : 0 < W.card)
    (hh : 1 ≤ h) (he : 32*exp 1*exp 1 ≤ h) :
    (exp 1 * (inside W).card / ((h:ℝ)*W.card) * p)^h ≤
      exp 1 * W.card*p * exp (1-h) := by
  let r := exp 1 * (inside W).card / ((h:ℝ)*W.card) * p
  have b : (1:ℝ) ≤ h := by exact_mod_cast hh
  have l : (0:ℝ)<W.card := by positivity
  have pos : (0:ℝ)<h := by linarith
  have a : r ≤ exp 1 * W.card*p/h := by
    unfold r
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) pos,inside_size]
    have g : W.card*((W.card:ℝ)-1)/2 ≤ (W.card:ℝ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right g
      (show 0 ≤ exp 1*p*h by have := hp.1; positivity)]
  have c : r ≤ exp (-1) := by
    apply a.trans
    rw [exp_neg,← one_div,div_le_div_iff₀ pos (exp_pos _)]
    linarith only [he,mul_le_mul_of_nonneg_left hs.le (sq_nonneg (exp 1))]
  have d : r ≤ exp 1 * W.card*p :=
    a.trans (div_le_self (by have := hp.1; positivity) b)
  have nn : 0 ≤ r := by unfold r; have := hp.1; positivity
  have e := mul_le_mul d (pow_le_pow_left₀ nn c (h-1)) (pow_nonneg nn _) (by have := hp.1; positivity)
  rw [← pow_succ',Nat.sub_add_cancel hh,← exp_nat_mul,Nat.cast_sub hh,Nat.cast_one,
    show ((h:ℝ)-1)*(-1) = 1-h by ring] at e
  exact e

lemma image_base (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : W.card*p < 32) (hw : 0 < W.card)
    (hg : Band n p) (hl : 0 < L n) (hh : 1 ≤ h) (he : 32*exp 1*exp 1 ≤ h)
    (hc : 10*log (L n) ≤ h) :
    exp 1*n/W.card * (exp 1 * (inside W).card / ((h:ℝ)*W.card) * p)^h ≤ imageRate n := by
  have a : (0:ℝ)<W.card := by positivity
  have b : exp 1*n/W.card * (exp 1*W.card*p) = exp 2*(n*p) := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    field_simp
  apply (mul_le_mul_of_nonneg_left (image_base_aux hp hs hw hh he)
    (by positivity : 0 ≤ exp 1*n/W.card)).trans
  rw [← mul_assoc,b]
  have e := mul_le_mul_of_nonneg_left hg.2 (exp_pos 2).le
  apply (mul_le_mul e (exp_le_exp.mpr (sub_le_sub le_rfl hc)) (exp_pos _).le (by positivity)).trans
  apply le_of_eq
  unfold imageRate
  rw [sub_eq_add_neg,exp_add,exp_neg,
    show exp (10*log (L n)) = L n^10 by
      rw [show (10:ℝ) = ↑(10:ℕ) by norm_num,exp_nat_mul,exp_log hl],
    show (3:ℝ)=2+1 by norm_num,exp_add]
  field_simp

theorem thin_image_bound (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hg : Band n p) (hl : 0 < L n) (hh : 1 ≤ h) (he : 32*exp 1*exp 1 ≤ h)
    (hc : 10*log (L n) ≤ h) (hr : imageRate n < 1) :
    prob (edges false n) p (fun u => ¬ThinImage p h u) ≤ imageRate n/(1-imageRate n) := by
  have r : 0 ≤ imageRate n := by unfold imageRate; positivity
  apply geo_sets hp r hr _ (fun W u => W.card*p < 32 ∧ h*W.card ≤ (u ∩ inside W).card)
  · intro u _ hu
    unfold ThinImage at hu
    push Not at hu
    exact hu
  intro W hw
  by_cases hs : W.card*p < 32
  · have g := (many_keys hp (inside_sub W) (h*W.card)).trans
      (choose_scaled (Nat.mul_pos hh hw) hp.1)
    rw [Nat.cast_mul,pow_mul] at g
    simp only [hs,true_and]
    apply (mul_le_mul (choose_exp n W.card hw) g (prob_bounds _ _ hp _).1 (by positivity)).trans
    rw [← mul_pow]
    have := hp.1
    exact pow_le_pow_left₀ (by positivity) (image_base hp hs hw hg hl hh he hc) _
  · simp [hs,prob,avg,ind,pow_nonneg r]

theorem thin_image_zero {p : ℕ → ℝ} (hp : Valid p) (hs : ∀ᶠ n in atTop, Band n (p n)) :
    Tendsto (fun n => prob (edges false n) (p n)
      (fun u => ¬ThinImage (p n) (colorParam n) u)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (geo_limit imageRate_zero)
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  filter_upwards [hs,log_top.eventually (eventually_gt_atTop 0),
    color_top.eventually (eventually_ge_atTop 1),color_top.eventually (eventually_ge_atTop (32*exp 1*exp 1)),
    imageRate_zero.eventually (gt_mem_nhds zero_lt_one)] with n g l a b r
  change (1:ℝ) ≤ colorParam n at a
  exact thin_image_bound (hp.closed n) g l (by exact_mod_cast a) b (color_lower n) r
end RT
