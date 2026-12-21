module

public import RandomThresholds.Matching

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

/-- A pivot between bounded and diverging expected edge counts. -/
def leafCut (n : ℕ) : ℝ := if 1 < n then L n / (n:ℝ)^2 else 1/2

lemma valid_cut : Valid leafCut := by
  intro n
  unfold leafCut
  split
  · rename_i hn
    have he : (1:ℝ)<n := by exact_mod_cast hn
    have h : 0 < L n := log_pos he
    refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
    have g : L n ≤ (n:ℝ)-1 := log_le_sub_one_of_pos (by positivity)
    nlinarith
  · norm_num

lemma Valid.min {p q : ℕ → ℝ} (hp : Valid p) (hq : Valid q) : Valid (p ⊓ q) :=
  fun n => ⟨lt_min (hp n).1 (hq n).1,lt_of_le_of_lt (min_le_left _ _) (hp n).2⟩

lemma Valid.max {p q : ℕ → ℝ} (hp : Valid p) (hq : Valid q) : Valid (p ⊔ q) :=
  fun n => ⟨lt_of_lt_of_le (hp n).1 (le_max_left _ _),max_lt (hp n).2 (hq n).2⟩

lemma paste_limit {f g w : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto f atTop (𝓝 c)) (hg : Tendsto g atTop (𝓝 c))
    (e : ∀ᶠ n in atTop, w n = f n ∨ w n = g n) : Tendsto w atTop (𝓝 c) := by
  apply tendsto_def.mpr
  intro S hS
  filter_upwards [hf.eventually (eventually_mem_set.mpr hS),
    hg.eventually (eventually_mem_set.mpr hS),e] with n a b h
  change w n ∈ S
  rcases h with h|h <;> rw [h] <;> assumption

lemma clip_limit (p q : ℕ → ℝ) (f : ℕ → ℝ → ℝ) {c : ℝ}
    (a : Tendsto (fun n => f n ((p ⊓ q) n)) atTop (𝓝 c))
    (b : Tendsto (fun n => f n ((p ⊔ q) n)) atTop (𝓝 c)) :
    Tendsto (fun n => f n (p n)) atTop (𝓝 c) := by
  apply paste_limit a b
  apply Eventually.of_forall
  intro n
  change f n (p n) = f n (min (p n) (q n)) ∨ f n (p n) = f n (max (p n) (q n))
  rcases le_total (p n) (q n) with h|h
  · exact Or.inl (by rw [min_eq_left h])
  · exact Or.inr (by rw [max_eq_left h])

variable {p : ℕ → ℝ} {d : Bool}

lemma cut_count (p : ℕ → ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(p ⊔ leafCut) n) atTop atTop := by
  apply tendsto_atTop_mono' _ _ log_top
  filter_upwards [eventually_gt_atTop 1] with n hn
  have e : leafCut n ≤ (p ⊔ leafCut) n := le_sup_right (a := p) (b := leafCut) n
  rw [leafCut,ite_eq_left hn,div_le_iff₀ (by positivity),mul_comm] at e
  exact e

lemma cut_sparse (d : Bool) (p : ℕ → ℝ) : Tendsto (shift d (p ⊓ leafCut)) atTop atBot := by
  have h := (logpow_small 1).const_mul (b d:ℝ)
  have e := h.add_atBot (tendsto_neg_atTop_atBot.comp log_top)
  apply tendsto_atBot_mono' _ _ e
  filter_upwards [eventually_gt_atTop 1] with n hn
  have he : (p ⊓ leafCut) n ≤ leafCut n := inf_le_right (a := p) (b := leafCut) n
  unfold shift
  apply le_trans (sub_le_sub (mul_le_mul_of_nonneg_left he (by positivity)) (le_refl _))
  simp only [leafCut,ite_eq_left hn,Function.comp_apply,pow_one]
  have : (n:ℝ) ≠ 0 := by positivity
  exact le_of_eq (by field_simp;ring)

lemma leafShift_of_shift (hs : Tendsto (shift d p) atTop atBot) :
    Tendsto (leafShift d p) atTop atBot := by
  apply tendsto_atBot_mono' _ _ hs
  rw [shift_eq_sum]
  filter_upwards [ll_top.eventually (eventually_ge_atTop 0)] with n hn
  exact le_add_of_nonneg_left hn

lemma cut_below (hs : Tendsto (leafShift d p) atTop atBot) :
    Tendsto (leafShift d (p ⊔ leafCut)) atTop atBot := by
  have h := leafShift_of_shift (cut_sparse d leafCut)
  rw [inf_idem] at h
  apply tendsto_atBot.mpr
  intro a
  filter_upwards [hs.eventually (eventually_le_atBot a),h.eventually (eventually_le_atBot a)]
    with n hn hg
  change (b d:ℝ)*n*max (p n) (leafCut n) - K n ≤ a
  rcases le_total (p n) (leafCut n) with e|e
  · rw [max_eq_right e]; exact hg
  · rw [max_eq_left e]; exact hn

lemma cut_matching (hp : Valid p) :
    Tendsto (fun n : ℕ => (n:ℝ)^3*(p ⊓ leafCut) n^2) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (logpow_small 2) ?_ ?_
  · exact Eventually.of_forall fun n => by positivity
  filter_upwards [eventually_gt_atTop 1] with n hn
  have he : (p ⊓ leafCut) n ≤ leafCut n := inf_le_right (a := p) (b := leafCut) n
  have h := (hp.min valid_cut n).1
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le he 2) (by positivity))
  simp only [leafCut,ite_eq_left hn]
  have : (n:ℝ) ≠ 0 := by positivity
  exact le_of_eq (by field_simp)
end RT
