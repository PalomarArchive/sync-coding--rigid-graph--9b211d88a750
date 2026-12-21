module

public import RandomThresholds.UniformPoisson

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p s l : ℝ}

/-- Secondary terms from a second missing arc or a second missing digon. -/
def secondaryCost (s : ℝ) := (3*s^4+2*s^5)*(2*s^2+s^3)

lemma secondary_bound (hl : 1 ≤ l) (hs : 0 ≤ s) (he : s ≤ l^4) :
    secondaryCost s ≤ 15*l^32 := by
  have a := pow_le_pow_left₀ hs he 4
  have b := pow_le_pow_left₀ hs he 5
  have c := pow_le_pow_left₀ hs he 2
  have d := pow_le_pow_left₀ hs he 3
  rw [← pow_mul] at a b c d
  have a' : s^4 ≤ l^20 := a.trans (pow_le_pow_right₀ hl (by decide))
  have c' : s^2 ≤ l^12 := c.trans (pow_le_pow_right₀ hl (by decide))
  norm_num at b d
  have f : 3*s^4+2*s^5 ≤ 5*l^20 := by linarith only [a',b]
  have g : 2*s^2+s^3 ≤ 3*l^12 := by linarith only [c',d]
  exact (mul_le_mul f g (by positivity) (by positivity)).trans_eq (by ring)

lemma primary_bound (hs : 0 ≤ s) :
    (3*s^4+2*s^5)*exp (-(s/2)) ≤ 1730 := by
  have c := damped_power hs 4 (by decide)
  have d := damped_power hs 5 (by decide)
  norm_num only [Nat.cast_ofNat] at c d
  linarith only [c,d]

lemma guarded_error_split (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |law true n p Core - law true n p NoBad| ≤ (1730+secondaryCost (n*(1-p))/n)/n := by
  have hs := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hp.2)
  apply (guarded_digon_error hn hp).trans
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (add_le_add (primary_bound hs) (le_refl _))
  exact le_of_eq (by unfold guardFactor secondaryCost; field_simp; ring)

theorem dense_band_error (hn : 8 ≤ n) (hl : 1 ≤ L n) (hs : 15*L n^32/n ≤ 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hd : n*(1-p) ≤ L n^4) :
    |law true n p Core - Dcore (n*(1-p))| ≤ 27131/(n:ℝ) := by
  have a := secondary_bound hl (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp.2)) hd
  have e := (div_le_div_of_nonneg_right a (Nat.cast_nonneg n)).trans hs
  have g := div_le_div_of_nonneg_right (add_le_add (le_refl (1730:ℝ)) e) (Nat.cast_nonneg n)
  apply (abs_sub_le _ (law true n p NoBad) _).trans
  apply (add_le_add ((guarded_error_split hn hp).trans g) (no_bad_rate hn hp)).trans
  rw [← add_div]
  norm_num

lemma secondary_eventual : ∀ᶠ n : ℕ in atTop, 15*L n^32/n ≤ 1 := by
  have h := (logpow_small 32).const_mul 15
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with n hn
  rwa [mul_div_assoc]
end RT
