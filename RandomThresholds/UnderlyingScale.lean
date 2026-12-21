module

public import RandomThresholds.DirectedUpper

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

def underRate (p : ℕ → ℝ) (n : ℕ) := 2*p n - p n^2
def mutualRate (p : ℕ → ℝ) (n : ℕ) := p n^2

variable {p : ℕ → ℝ}

lemma Valid.underRate (hp : Valid p) : Valid (RT.underRate p) := by
  intro n
  unfold RT.underRate
  constructor
  · nlinarith [(hp n).1,(hp n).2]
  · nlinarith [sq_pos_of_pos (sub_pos.mpr (hp n).2)]

lemma Valid.mutualRate (hp : Valid p) : Valid (RT.mutualRate p) :=
  fun n => ⟨pow_pos (hp n).1 _,pow_lt_one₀ (hp n).1.le (hp n).2 (by decide)⟩

lemma under_close_small {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (h : n*r ≤ 3*L n) : n*r^2 ≤ 9*(L n^2 / n) := by
  have he : (0:ℝ)<n := by positivity
  rw [← mul_div_assoc,le_div_iff₀ he]
  linarith only [pow_le_pow_left₀ (by positivity) h 2]

lemma under_shift_above (hp : Valid p) (hs : Tendsto (leafShift true p) atTop atTop) :
    Tendsto (leafShift false (underRate p)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [hs.eventually (eventually_ge_atTop (a+1)),eventually_gt_atTop 0,
    (logpow_small 2).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/9)),
    log_top.eventually (eventually_gt_atTop (max 0 a))] with n hx hn he hl
  change L n^2 / n < 1/9 at he
  simp only [leafShift,sizeMean,b,underRate,Bool.false_eq_true,ite_false,ite_true,Nat.cast_one,
    Nat.cast_ofNat,one_mul] at hx ⊢
  by_cases h : n*p n ≤ 3*L n
  · linarith only [hx,he,under_close_small hn (hp n).1 h]
  · obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (show max 0 a < L n from hl)
    have e : p n ≤ 2*p n-p n^2 := by nlinarith [(hp n).1,(hp n).2]
    unfold K
    linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) n),
      log_le_sub_one_of_pos h₁,h₂,h]

lemma under_shift_window (hp : Valid p) {c : ℝ} (hs : Tendsto (leafShift true p) atTop (𝓝 c)) :
    Tendsto (leafShift false (underRate p)) atTop (𝓝 c) := by
  have h := low_scale (d := true) (p := p) (c := c+1)
    ((hs.eventually (gt_mem_nhds (show c<c+1 by linarith))).mono fun _ g => g.le)
  have e := (logpow_small 2).const_mul 9
  rw [mul_zero] at e
  have g : Tendsto (fun n : ℕ => n*p n^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [h,eventually_gt_atTop 0] with n hx hn
    norm_num [sizeMean,b] at hx
    exact under_close_small hn (hp n).1 (by
      linarith only [hx,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hp n).1.le])
  have a := hs.sub g
  rw [sub_zero] at a
  exact a.congr' (Eventually.of_forall fun n => by
    simp [leafShift,sizeMean,b,underRate];ring)

lemma under_shift_below (hs : Tendsto (leafShift true p) atTop atBot) :
    Tendsto (leafShift false (underRate p)) atTop atBot := by
  apply tendsto_atBot_mono' _ _ hs
  apply Eventually.of_forall
  intro n
  norm_num [leafShift,sizeMean,b,underRate]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (p n))]

theorem under_curve (hp : Valid p) :
    Approx (fun n => F (leafShift false (underRate p) n)) (fun n => F (x p n)) := by
  rw [x_leaf]
  apply reassemble_leaf true (fun n r => F ((b false:ℝ)*n*(2*r-r^2)-K n)) _ _ _ hp
  · exact fun _ _ h => curveF.bot.comp (under_shift_below h)
  · exact fun _ h e => curveF.top.comp (under_shift_above h e)
  · exact fun _ h _ e => (curveF.cont.tendsto _).comp (under_shift_window h e)
end RT
