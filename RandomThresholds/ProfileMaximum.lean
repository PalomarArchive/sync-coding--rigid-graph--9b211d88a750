module

public import RandomThresholds.ProfileRoot

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {x a δ : ℝ}

lemma profile_strict (hd : 0 ≤ δ) (ha : 0 < a) (e : peakEq δ a = 1)
    (v : x ≠ a) : profile δ x < profile δ a := by
  let r := (x-a)/(a+δ)
  have g : 0 < a+δ := by positivity
  have ne : r ≠ 0 := div_ne_zero (sub_ne_zero.mpr v) g.ne'
  have b : x+δ < (a+δ)*exp r := by
    have t := mul_lt_mul_of_pos_left (add_one_lt_exp ne) g
    have u : (a+δ)*r = x-a := mul_div_cancel₀ _ g.ne'
    linarith only [t,u]
  have f : r = (x-a)*(1-exp (-a)) := by
    unfold peakEq at e
    apply (div_eq_iff g.ne').mpr
    rw [mul_assoc,mul_comm (1-exp (-a)),e,mul_one]
  have q := mul_le_mul_of_nonneg_right (add_one_le_exp (a-x)) (exp_pos (-a)).le
  rw [← exp_add,show a-x + -a = -x by ring] at q
  rw [profile,profile,slopeF_exp,slopeF_exp]
  apply (mul_lt_mul_of_pos_right b (exp_pos _)).trans_le
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [q,f])) g.le

lemma profile_abs_reflect (hd : 0 ≤ δ) (hx : x < 0) :
    |profile δ x| < profile δ (-x) := by
  have q := abs_add_le x δ
  rw [abs_of_neg hx,abs_of_nonneg hd] at q
  rw [profile,profile,abs_mul,abs_of_nonneg (slopeF_range _).1]
  exact (mul_le_mul_of_nonneg_right q (slopeF_range _).1).trans_lt
    (mul_lt_mul_of_pos_left (slopeF_reflect hx) (by linarith))

lemma profile_le_at_root (hd : 0 ≤ δ) (ha : 0 < a) (e : peakEq δ a = 1) (x : ℝ) :
    profile δ x ≤ profile δ a := by
  by_cases v : x = a
  · exact le_of_eq (congrArg _ v)
  · exact (profile_strict hd ha e v).le

lemma profile_abs_strict (hd : 0 ≤ δ) (ha : 0 < a) (e : peakEq δ a = 1)
    (v : x ≠ a) : |profile δ x| < profile δ a := by
  rcases lt_or_ge x 0 with q|q
  · exact (profile_abs_reflect hd q).trans_le (profile_le_at_root hd ha e _)
  · rw [abs_of_nonneg (show 0 ≤ profile δ x from
      mul_nonneg (add_nonneg q hd) (slopeF_range _).1)]
    exact profile_strict hd ha e v

/-- Offset of the largest absolute coefficient for a fixed shift. -/
def peakOffset (δ : ℝ) := Classical.choose
  (peakEq_root (show 0 ≤ max δ 0 from le_max_right _ _))

def peakValue (δ : ℝ) := profile δ (peakOffset δ)

theorem peak_spec (hd : 0 ≤ δ) :
    peakOffset δ ∈ Set.Ioo (0:ℝ) 2 ∧ peakEq δ (peakOffset δ) = 1 := by
  have h := Classical.choose_spec (peakEq_root (show 0 ≤ max δ 0 from le_max_right _ _))
  change peakOffset δ ∈ Set.Ioo (0:ℝ) 2 ∧ peakEq (max δ 0) (peakOffset δ) = 1 at h
  rwa [max_eq_left hd] at h

lemma peak_unique (hd : 0 ≤ δ) (hx : 0 ≤ x) (h : peakEq δ x = 1) : x = peakOffset δ :=
  (peakEq_mono hd).injOn hx (peak_spec hd).1.1.le (h.trans (peak_spec hd).2.symm)

lemma peakValue_pos (hd : 0 ≤ δ) : 0 < peakValue δ := by
  have g := (peak_spec hd).1.1
  rw [peakValue,profile,slopeF_exp]
  positivity

theorem profile_maximum (hd : 0 ≤ δ) (x : ℝ) :
    |profile δ x| ≤ peakValue δ ∧ (|profile δ x| = peakValue δ ↔ x = peakOffset δ) := by
  by_cases v : x = peakOffset δ
  · rw [v,← peakValue,abs_of_pos (peakValue_pos hd)]
    simp
  have h := profile_abs_strict hd (peak_spec hd).1.1 (peak_spec hd).2 v
  exact ⟨h.le,iff_of_false h.ne v⟩

lemma peak_strictMono : StrictMonoOn peakValue (Set.Ici 0) := by
  intro δ h a ha v
  have g := (peak_spec h).1.1
  apply lt_of_lt_of_le _ (profile_le_at_root ha (peak_spec ha).1.1 (peak_spec ha).2 (peakOffset δ))
  rw [peakValue,profile,profile]
  exact mul_lt_mul_of_pos_right (by linarith) (by rw [slopeF_exp];positivity)

end RT
