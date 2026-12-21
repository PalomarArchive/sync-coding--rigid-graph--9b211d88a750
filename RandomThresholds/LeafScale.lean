module

public import RandomThresholds.LeafMoments

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

def sizeMean (d : Bool) (p : ℕ → ℝ) (n : ℕ) := (b d:ℝ)*n*p n
def leafShift (d : Bool) (p : ℕ → ℝ) (n : ℕ) := sizeMean d p n - K n

lemma exp_L {n : ℕ} (hn : 0 < n) : exp (L n) = n := exp_log (by positivity)
lemma exp_K {n : ℕ} (hn : 1 < n) : exp (K n) = n * L n := by
  have pos : 0 < L n := log_pos (by exact_mod_cast hn)
  rw [K,exp_add,exp_log pos,exp_L (by omega)]

lemma K_top : Tendsto K atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [log_top.eventually (eventually_ge_atTop a),
    ll_top.eventually (eventually_ge_atTop 0)] with n h g
  exact le_add_of_le_of_nonneg h g

lemma K_ratio : Tendsto (fun n => K n / L n) atTop (𝓝 1) := by
  have u := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ll_top
  have h := (tendsto_const_nhds (x := (1:ℝ))).add u
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [log_top.eventually (eventually_gt_atTop 0)] with n hn
  change 0 < L n at hn
  simp only [Function.comp_apply,pow_one,exp_neg,exp_log hn,K,add_mul,mul_inv_cancel₀ hn.ne',div_eq_mul_inv]

lemma K_small (d : Bool) {p : ℕ → ℝ} (hp : Valid p)
    (h : ∀ᶠ n in atTop, sizeMean d p n ≤ 3 * L n) :
    Tendsto p atTop (𝓝 0) ∧ Tendsto (fun n => K n*p n) atTop (𝓝 0) := by
  have up : ∀ᶠ n in atTop, p n ≤ 3*(L n / n) := by
    filter_upwards [h,eventually_gt_atTop 0] with n hn he
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<n)]
    have a : (1:ℝ) ≤ b d := by cases d <;> norm_num [b]
    unfold sizeMean at hn
    linarith only [hn,mul_le_mul_of_nonneg_right a (mul_nonneg (Nat.cast_nonneg n) (hp n).1.le)]
  have g := (logpow_small 1).const_mul 3
  rw [mul_zero] at g
  have j := (logpow_small 2).const_mul 3
  rw [mul_zero] at j
  have e : Tendsto (fun n => L n * p n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds j ?_ ?_
    · filter_upwards [log_top.eventually (eventually_ge_atTop 0)] with n hn
      exact mul_nonneg hn (hp n).1.le
    · filter_upwards [log_top.eventually (eventually_ge_atTop 0),up] with n hn hu
      apply (mul_le_mul_of_nonneg_left hu (show 0 ≤ L n from hn)).trans
      exact le_of_eq (by ring)
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g
    (Eventually.of_forall fun n => (hp n).1.le) (by simpa using up),?_⟩
  have v := K_ratio.mul e
  rw [mul_zero] at v
  apply v.congr'
  filter_upwards [log_top.eventually (eventually_gt_atTop 0)] with n hn
  have hL : L n ≠ 0 := (show 0 < L n from hn).ne'
  field_simp

variable {p : ℕ → ℝ} {c : ℝ} {d : Bool}

lemma K_window_ratio (hs : Tendsto (leafShift d p) atTop (𝓝 c)) :
    Tendsto (fun n => sizeMean d p n / L n) atTop (𝓝 1) := by
  have e := K_ratio.add (hs.mul log_top.inv_tendsto_atTop)
  rw [mul_zero,add_zero] at e
  apply e.congr'
  apply Eventually.of_forall
  intro n
  simp only [Pi.inv_apply,leafShift,div_eq_mul_inv]; ring

lemma low_scale (h : ∀ᶠ n in atTop, leafShift d p n ≤ c) :
    ∀ᶠ n in atTop, sizeMean d p n ≤ 3*L n := by
  filter_upwards [h,log_top.eventually (eventually_gt_atTop 0),
    log_top.eventually (eventually_ge_atTop c)] with n hn hl e
  change c ≤ L n at e
  unfold leafShift K at hn
  linarith only [e,hn,log_le_sub_one_of_pos (show 0 < L n from hl)]

lemma window_scale (hp : Valid p) (hs : Tendsto (leafShift d p) atTop (𝓝 c)) :
    Tendsto p atTop (𝓝 0) ∧ Tendsto (fun n => K n*p n) atTop (𝓝 0) :=
  K_small d hp (low_scale (c := c+1) (hs.eventually (gt_mem_nhds (show c < c+1 by linarith)) |>.mono fun _ h => h.le))

lemma window_base (hp : Valid p) (hs : Tendsto (leafShift d p) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)*L n*(1-p n)^(b d*n)) atTop (𝓝 (exp (-c))) := by
  obtain ⟨h0,hK⟩ := window_scale hp hs
  have low := (hs.neg.sub hK).div ((tendsto_const_nhds (x := (1:ℝ))).sub h0) (by norm_num)
  simp only [sub_zero,div_one] at low
  have lim : Tendsto (fun n => K n + ↑(b d*n)*log (1-p n)) atTop (𝓝 (-c)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low hs.neg ?_ ?_
    · apply Eventually.of_forall
      intro n
      have e := mul_le_mul_of_nonneg_left (log_absent (hp n)).1
        (Nat.cast_nonneg (α := ℝ) (b d*n))
      simp only [Pi.div_apply,leafShift,sizeMean,Nat.cast_mul] at e ⊢
      rw [div_le_iff₀ (sub_pos.mpr (hp n).2)]
      linarith only [e]
    · apply Eventually.of_forall
      intro n
      have e := mul_le_mul_of_nonneg_left (log_absent (hp n)).2
        (Nat.cast_nonneg (α := ℝ) (b d*n))
      simp only [leafShift,sizeMean,Nat.cast_mul] at e ⊢
      linarith only [e]
  apply lim.rexp.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  simp only [exp_add,exp_K hn,exp_nat_mul,exp_log (sub_pos.mpr (hp n).2)]

lemma shifted_base (hp : Valid p) (hs : Tendsto (leafShift d p) atTop (𝓝 c))
    (k : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)*L n*(1-p n)^(b d*n-k)) atTop (𝓝 (exp (-c))) := by
  have hq := ((tendsto_const_nhds (x := (1:ℝ))).sub (window_scale hp hs).1).pow k
  have e := (window_base hp hs).div hq (by simp)
  simp only [sub_zero,one_pow,div_one] at e
  apply e.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  have ne : (1-p n)^k ≠ 0 := (pow_pos (sub_pos.mpr (hp n).2) k).ne'
  have h : k ≤ b d*n := by cases d <;> norm_num [b] <;> omega
  simp only [Pi.div_apply]
  rw [div_eq_iff ne,mul_assoc (↑n * L n),← pow_add,Nat.sub_add_cancel h]

theorem external_one_limit (hp : Valid p) (hs : Tendsto (leafShift d p) atTop (𝓝 c))
    (k : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)*oneMass (b d*(n-k)) (p n)) atTop (𝓝 (exp (-c))) := by
  have e := (K_window_ratio hs).sub
    ((((window_scale hp hs).1).const_mul (↑(b d*k):ℝ)).mul log_top.inv_tendsto_atTop)
  simp only [mul_zero,sub_zero] at e
  have g := (shifted_base hp hs (b d*k+1)).mul e
  rw [mul_one] at g
  apply g.congr'
  filter_upwards [eventually_ge_atTop k,log_top.eventually (eventually_gt_atTop 0)] with n hn hL
  have ne : L n ≠ 0 := (show 0 < L n from hL).ne'
  simp only [oneMass,Pi.inv_apply,sizeMean,Nat.cast_mul,Nat.cast_sub hn]
  rw [Nat.mul_sub, Nat.sub_sub]
  field_simp

theorem external_low_limit (hp : Valid p) (hs : Tendsto (leafShift d p) atTop (𝓝 c))
    (k : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)*lowMass (b d*(n-k)) (p n)) atTop (𝓝 (exp (-c))) := by
  have e := ((shifted_base hp hs (b d*k)).mul log_top.inv_tendsto_atTop).add
    (external_one_limit hp hs k)
  rw [mul_zero,zero_add] at e
  apply e.congr'
  filter_upwards [log_top.eventually (eventually_gt_atTop 0)] with n hL
  have ne : L n ≠ 0 := (show 0 < L n from hL).ne'
  simp only [lowMass,Pi.inv_apply,Nat.mul_sub]
  field_simp
end RT
