module

public import RandomThresholds.GuardRate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p s : ℝ}

lemma exp_log_inv (hn : 0 < n) : exp (-L n) = 1/(n:ℝ) := by
  rw [exp_neg,exp_L hn,one_div]

lemma geo_error_bound (hn : 2 ≤ n) : geoError n ≤ 2/(n:ℝ) := by
  have e : (2:ℝ) ≤ n := by exact_mod_cast hn
  have a : 1/(n:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) e
  rw [geoError,exp_log_inv (by omega),div_le_iff₀ (by linarith : (0:ℝ)<1-1/n)]
  have g := mul_le_mul_of_nonneg_left (by linarith : (1:ℝ)/2 ≤ 1-1/n)
    (by positivity : (0:ℝ) ≤ 2/n)
  exact le_trans (le_of_eq (by ring)) g

lemma degree_error_bound : ∀ᶠ n in atTop, degreeError n ≤ 1/(n:ℝ) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0:ℝ)<20))).const_mul
      (20^2*exp 2)
  rw [mul_zero] at h
  filter_upwards [eventually_gt_atTop 0,h.eventually (ge_mem_nhds zero_lt_one)] with n hn g
  rw [le_div_iff₀ (by positivity)]
  simp only [Function.comp_apply] at g
  apply le_trans _ g
  exact le_of_eq (by unfold degreeError; rw [sub_eq_add_neg,exp_add]; ring)

theorem central_error_rate : ∀ᶠ n in atTop, centralError n ≤ 4/(n:ℝ) := by
  filter_upwards [eventually_ge_atTop 2,degree_error_bound] with n hn e
  rw [centralError,exp_log_inv (by omega)]
  exact (add_le_add (add_le_add (le_refl _) e) (geo_error_bound hn)).trans_eq (by ring)

/-- A single cutoff for the central graph estimate, including its explicit error. -/
theorem central_uniform_rate : ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Icc (0:ℝ) 1,
    L n^4 ≤ n*min p (1-p) → 1-4/(n:ℝ) ≤ law false n p Core := by
  filter_upwards [central_numbers,central_error_rate] with n a e
  intro p hp h
  obtain ⟨hn,hl,hb,hc,hd⟩ := a
  exact (sub_le_sub_left e 1).trans (central_graph_bound hp hn hl hb hc (hd.trans h))

theorem mutual_uniform_rate : ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Icc (1/2:ℝ) 1,
    L n^4 ≤ n*(1-p) → 1-4/(n:ℝ) ≤ law true n p Core := by
  filter_upwards [central_uniform_rate,bulk_quarter] with n g e
  intro p hp h
  have nn : p ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hp.1],hp.2⟩
  apply le_trans _ (core_transfer n nn).2
  apply g _ ⟨sq_nonneg p,pow_le_one₀ nn.1 hp.2⟩
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  exact le_min (e.trans (mul_le_mul_of_nonneg_left (by nlinarith [hp.1]) (Nat.cast_nonneg _)))
    (h.trans (mul_le_mul_of_nonneg_left (by nlinarith [hp.1,hp.2]) (Nat.cast_nonneg _)))

lemma dc_tail_exp (hs : 0 ≤ s) : 1-Dcore s ≤ 2 * exp (-s) := by
  have a : 1-Dcore s ≤ mu s := by
    unfold Dcore
    linarith only [add_one_le_exp (-mu s)]
  apply a.trans
  have b := pow_div_factorial_le_exp s hs 2
  norm_num [Nat.factorial] at b
  have g : s^2 * exp (-s) ≤ 2 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [b]
  rw [mu,show -2*s = -s + -s by ring,exp_add]
  linarith only [mul_le_mul_of_nonneg_right g (exp_pos (-s)).le,
    mul_nonneg (sq_nonneg s) (exp_pos (-4*s)).le]

lemma dc_tail_log (hn : 0 < n) (hl : 1 ≤ L n) (h : L n^4 ≤ s) :
    1-Dcore s ≤ 2/(n:ℝ) := by
  have a : L n ≤ s := (le_self_pow₀ hl (by decide : (4:ℕ) ≠ 0)).trans h
  have b := exp_le_exp.mpr (neg_le_neg a)
  rw [exp_log_inv hn] at b
  exact (dc_tail_exp (by linarith : 0 ≤ s)).trans
    ((mul_le_mul_of_nonneg_left b zero_le_two).trans_eq (by ring))
end RT
