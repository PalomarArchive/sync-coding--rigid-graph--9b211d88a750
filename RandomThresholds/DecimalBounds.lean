module

public import RandomThresholds.RootCertificate
public import RandomThresholds.SharpBound

@[expose] public section
noncomputable section
namespace RT
open Real Set Filter Topology

lemma Dcore_certificate {s l u a b : ℝ} (h : l < mu s ∧ mu s < u)
    (hu : |-u| ≤ 0.14) (hl : |-l| ≤ 0.14)
    (ha : a + 1/10^16 < expTen (-u)) (hb : expTen (-l) < b - 1/10^16) :
    a < Dcore s ∧ Dcore s < b := by
  unfold Dcore
  constructor
  · apply lt_trans _ (exp_lt_exp.mpr (neg_lt_neg h.2))
    linarith only [ha,(abs_le.mp (expTen_error hu)).1]
  · apply lt_trans (exp_lt_exp.mpr (neg_lt_neg h.1))
    linarith only [hb,(abs_le.mp (expTen_error hl)).2]

theorem Dcore_minimum_digits {s : ℝ} (hs : 1 ≤ s) (hz : slope s = 0) :
    0.880927572210 < Dcore s ∧ Dcore s < 0.880927572213 := by
  apply Dcore_certificate (mu_root_certificate hs hz) <;> norm_num [expTen]

theorem Dcore_one_digits : 0.881458405950 < Dcore 1 ∧ Dcore 1 < 0.881458405952 := by
  apply Dcore_certificate mu_one_certificate <;> norm_num [expTen]

/-- The sharp limiting lower bound with certified decimals and an attaining sequence. -/
theorem dense_sharp_digits :
    ∃ s : ℝ, s ∈ Ioo 1.067110014815 1.067110014816 ∧ slope s = 0 ∧
      Dcore s ∈ Ioo 0.880927572210 0.880927572213 ∧
      (∀ r, 0 ≤ r → r ≠ s → Dcore s < Dcore r) ∧
      (∀ p, Valid p → (∀ᶠ n in atTop, 1/2 ≤ p n) → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, Dcore s - ε < law true n (p n) Core) ∧
      Tendsto (fun n => law true n (endpointRate s n) Core) atTop (𝓝 (Dcore s)) := by
  obtain ⟨s,hs,_,hz,hb,ht⟩ := dense_sharp_bound
  obtain ⟨r,_,_,_,uniq,hm⟩ := unique_minimum
  obtain rfl := uniq s (zero_le_one.trans hs.le) hz
  exact ⟨_,root_certificate hs.le hz,hz,Dcore_minimum_digits hs.le hz,hm,hb,ht⟩

theorem dense_decimal_lower {p : ℕ → ℝ} (hp : Valid p) (hd : ∀ᶠ n in atTop, 1/2 ≤ p n) :
    ∀ᶠ n in atTop, 0.880927572210 < law true n (p n) Core := by
  obtain ⟨s,_,_,e,_,h,_⟩ := dense_sharp_digits
  simpa only [sub_sub_cancel] using h p hp hd _ (sub_pos.mpr e.1)

theorem endpoint_one_digits :
    ∀ᶠ n : ℕ in atTop, law true n (1-1/n) Core ∈ Ioo 0.881458405950 0.881458405952 := by
  have e := (endpoint_example zero_lt_one).2.1
  filter_upwards [endpoint_eventual zero_lt_one, e.eventually (Ioo_mem_nhds
    Dcore_one_digits.1 Dcore_one_digits.2)] with n hn g
  rwa [← hn.1]
end RT
