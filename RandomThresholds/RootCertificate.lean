module

public import RandomThresholds.TaylorBounds

@[expose] public section
noncomputable section
namespace RT
open Real Set

lemma slope_bracket : 0 < slope 1.067110014815 ∧ slope 1.067110014816 < 0 := by
  unfold slope
  constructor
  · linarith only [exp_left_certificate.1]
  · linarith only [exp_right_certificate.2]

theorem root_certificate {s : ℝ} (hs : 1 ≤ s) (hz : slope s = 0) :
    1.067110014815 < s ∧ s < 1.067110014816 := by
  constructor
  · by_contra! h
    have := slope_anti.antitoneOn hs (show 1 ≤ (1.067110014815:ℝ) by norm_num) h
    linarith only [this,hz,slope_bracket.1]
  · by_contra! h
    have := slope_anti.antitoneOn (show 1 ≤ (1.067110014816:ℝ) by norm_num) hs h
    linarith only [this,hz,slope_bracket.2]

lemma mu_interval {s l u a b : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ a)
    (h : l ≤ s ∧ s ≤ u) (e : a ≤ exp (-2*s) ∧ exp (-2*s) ≤ b)
    (hp : 0 ≤ a-b^2/2) :
    l^2*(a-b^2/2) ≤ mu s ∧ mu s ≤ u^2*(b-a^2/2) := by
  rw [mu,show -4*s = -2*s + -2*s by ring,exp_add,← sq]
  have ne := exp_pos (-2*s)
  have hs := hl.trans h.1
  have g : a - b^2/2 ≤ exp (-2*s) - exp (-2*s)^2/2 := by gcongr <;> first | exact e.1 | exact e.2
  have j : exp (-2*s) - exp (-2*s)^2/2 ≤ b - a^2/2 := by gcongr <;> first | exact e.1 | exact e.2
  exact ⟨mul_le_mul (pow_le_pow_left₀ hl h.1 _) g hp (sq_nonneg _),
    mul_le_mul (pow_le_pow_left₀ hs h.2 _) j (hp.trans g) (sq_nonneg _)⟩

lemma mu_root_certificate {s : ℝ} (hs : 1 ≤ s) (hz : slope s = 0) :
    0.126779867308 < mu s ∧ mu s < 0.126779867310 := by
  obtain ⟨l,u⟩ := root_certificate hs hz
  have a := exp_right_certificate.1.trans (exp_lt_exp.mpr (show -2*1.067110014816 < -2*s by linarith))
  have b := lt_trans (exp_lt_exp.mpr (show -2*s < -2*1.067110014815 by linarith)) exp_left_certificate.2
  have e := mu_interval (by norm_num) (by norm_num) ⟨l.le,u.le⟩ ⟨a.le,b.le⟩ (by norm_num)
  exact ⟨lt_of_lt_of_le (by norm_num) e.1,lt_of_le_of_lt e.2 (by norm_num)⟩

lemma mu_one_certificate : 0.126177463792 < mu 1 ∧ mu 1 < 0.126177463793 := by
  obtain ⟨a,b⟩ := exp_unit_certificate
  have e := mu_interval zero_le_one (by norm_num) ⟨le_rfl,le_rfl⟩ ⟨a.le,b.le⟩ (by norm_num)
  exact ⟨lt_of_lt_of_le (by norm_num) e.1,lt_of_le_of_lt e.2 (by norm_num)⟩
end RT
