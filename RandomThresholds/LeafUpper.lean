module

public import RandomThresholds.LeafWindow

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {p : ℕ → ℝ} {d : Bool}

lemma leaf_proxy (d : Bool) (p : ℕ → ℝ) {n : ℕ} (hn : 1 < n) :
    n * sizeMean d p n * exp (-sizeMean d p n) =
    sizeMean d p n / L n * exp (-leafShift d p n) := by
  have pos : 0 < L n := log_pos (by exact_mod_cast hn)
  rw [leafShift,neg_sub,sub_eq_add_neg,exp_add,exp_K hn]
  field_simp

lemma leaf_proxy_top (hs : Tendsto (leafShift d p) atTop atTop) :
    Tendsto (fun n : ℕ => n * sizeMean d p n * exp (-sizeMean d p n)) atTop (𝓝 0) := by
  have h := (K_ratio.mul (tendsto_exp_neg_atTop_nhds_zero.comp hs)).add
    (((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hs).mul log_top.inv_tendsto_atTop)
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [leaf_proxy d p hn]
  simp only [Function.comp_apply,Pi.inv_apply,pow_one,leafShift,div_eq_mul_inv]
  ring

lemma leaf_mean_upper (d : Bool) {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) {n : ℕ} (hn : 2 ≤ n) :
    leafMean d n r ≤ n * ((b d:ℝ)*n*r) * exp (-((b d:ℝ)*n*r)) * exp 3 := by
  have e := mul_le_mul_of_nonneg_left (log_absent hr).2
    (Nat.cast_nonneg (α := ℝ) (b d*(n-1)-1))
  have he : 1 ≤ b d*(n-1) := by cases d <;> norm_num [b] <;> omega
  have q : (1-r)^(b d*(n-1)-1) ≤ exp (-((b d:ℝ)*n*r)) * exp 3 := by
    rw [← exp_log (pow_pos (sub_pos.mpr hr.2) (b d*(n-1)-1)), log_pow,← exp_add,exp_le_exp]
    simp only [Nat.cast_sub he,Nat.cast_mul,Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one] at e ⊢
    cases d <;> norm_num [b] at e ⊢ <;> linarith only [e,hr.2]
  unfold leafMean oneMass
  rw [← mul_assoc, mul_assoc (n * ((b d:ℝ)*n*r))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by rw [Nat.cast_mul]; gcongr; omega) hr.1.le)
    (Nat.cast_nonneg _)) q (pow_nonneg (sub_pos.mpr hr.2).le _)
    (by have := hr.1; positivity)

theorem leaf_mean_above (hp : Valid p) (hs : Tendsto (leafShift d p) atTop atTop) :
    Tendsto (fun n => leafMean d n (p n)) atTop (𝓝 0) := by
  have h := (leaf_proxy_top hs).mul_const (exp 3)
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · apply Eventually.of_forall
    intro n
    have := (hp n).1
    have := sub_pos.mpr (hp n).2
    unfold leafMean oneMass
    positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact leaf_mean_upper d (hp n) hn

theorem no_leaf_above (hp : Valid p) (hs : Tendsto (leafShift d p) atTop atTop) :
    Tendsto (fun n => prob (edges d n) (p n) (fun u => J d u = 0)) atTop (𝓝 1) := by
  have g := (tendsto_const_nhds (x := (1:ℝ))).sub (leaf_mean_above hp hs)
  rw [sub_zero] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' g tendsto_const_nhds ?_
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).2)
  apply Eventually.of_forall
  intro n
  have e : prob (edges d n) (p n) (fun u => ¬ J d u = 0) ≤ leafMean d n (p n) := by
    rw [← leaf_mean]
    apply avg_mono _ _ (hp.closed n)
    intro u _
    by_cases h : J d u = 0
    · simp [ind,h]
    · simp [ind,h,show 1 ≤ J d u from Nat.one_le_iff_ne_zero.mpr h]
  rw [prob_not _ _ (fun u => J d u = 0)] at e
  linarith

theorem twoPlus_above (hp : Valid p) (hs : Tendsto (leafShift d p) atTop atTop) :
    Tendsto (fun n => prob (edges d n) (p n) (twoPlus d)) atTop (𝓝 1) := by
  apply twoPlus_of_limits hp (no_leaf_above hp hs)
  rw [shift_eq_sum]
  exact ll_top.atTop_add_atTop hs
end RT
