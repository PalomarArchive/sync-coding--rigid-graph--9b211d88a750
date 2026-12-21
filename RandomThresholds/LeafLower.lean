module

public import RandomThresholds.LeafUpper

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {p : ℕ → ℝ} {d : Bool}

lemma below_scale (hp : Valid p) (hs : Tendsto (leafShift d p) atTop atBot) :
    Tendsto p atTop (𝓝 0) ∧ Tendsto (fun n => K n*p n) atTop (𝓝 0) :=
  K_small d hp (low_scale (c := 0) (hs.eventually (eventually_le_atBot 0)))

lemma leaf_proxy_bot (hp : Valid p) (hs : Tendsto (leafShift d p) atTop atBot)
    (he : Tendsto (fun n : ℕ => (n:ℝ)^2 * p n) atTop atTop) :
    Tendsto (fun n : ℕ => n * sizeMean d p n * exp (-sizeMean d p n)) atTop atTop := by
  have g := tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp hs)
  have h := tendsto_exp_atTop.comp (log_top.atTop_div_const (by norm_num : (0:ℝ)<2))
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [he.eventually (eventually_ge_atTop (a / exp (-1))),
    g.eventually (eventually_ge_atTop (2*a)),h.eventually (eventually_ge_atTop a),
    eventually_gt_atTop 1, log_top.eventually (eventually_gt_atTop 0)] with n h1 h2 h3 hn hl
  have hn' : 0 < n := by omega
  have hr := (hp n).1
  have hb : (1:ℝ) ≤ b d := by cases d <;> norm_num [b]
  by_cases hd : sizeMean d p n ≤ 1
  · apply (div_le_iff₀ (exp_pos (-1))).mp h1 |>.trans
    have h4 := mul_le_mul_of_nonneg_right hb (show 0 ≤ (n:ℝ)^2*p n by positivity)
    exact mul_le_mul (by unfold sizeMean; linarith only [h4])
      (exp_le_exp.mpr (neg_le_neg hd)) (exp_pos _).le (by unfold sizeMean; positivity)
  by_cases hd' : sizeMean d p n ≤ L n / 2
  · change a ≤ exp (L n / 2) at h3
    calc
      a ≤ exp (L n / 2) := h3
      _ ≤ exp (L n + -sizeMean d p n) := exp_le_exp.mpr (by linarith)
      _ ≤ _ := by
        rw [exp_add,exp_L hn']
        gcongr
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) (le_of_not_ge hd)
  · change 2*a ≤ exp (-leafShift d p n) at h2
    rw [leaf_proxy d p hn]
    have e : 1/2 ≤ sizeMean d p n / L n := (le_div_iff₀ (show 0 < L n from hl)).mpr (by linarith)
    linarith only [mul_le_mul_of_nonneg_right e (exp_pos (-leafShift d p n)).le,h2]

lemma leaf_mean_lower (d : Bool) {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) {n : ℕ} (hn : 2 ≤ n)
    (hl : (b d:ℝ)*n*r ≤ K n) (hc : K n*r + r ≤ 1) :
    (exp (-1)/2) * (n * ((b d:ℝ)*n*r) * exp (-((b d:ℝ)*n*r))) ≤ leafMean d n r := by
  have hq := sub_pos.mpr hr.2
  have e := mul_le_mul_of_nonneg_left (log_absent hr).1
    (Nat.cast_nonneg (α := ℝ) (b d*n))
  have q : exp (-((b d:ℝ)*n*r)) * exp (-1) ≤ (1-r)^(b d*(n-1)-1) := by
    apply le_trans _ (pow_le_pow_of_le_one hq.le (sub_le_self _ hr.1.le)
      (show b d*(n-1)-1 ≤ b d*n from (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))))
    rw [← exp_log (pow_pos hq (b d*n)),log_pow,← exp_add,exp_le_exp]
    rw [Nat.cast_mul] at e ⊢
    apply le_of_mul_le_mul_right _ hq
    linarith only [e,hc,mul_le_mul_of_nonneg_right hl hr.1.le]
  have l : ((b d:ℝ)*n*r)/2 ≤ ↑(b d*(n-1))*r := by
    rw [Nat.cast_mul,Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
    have h : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg (Nat.cast_nonneg (α := ℝ) (b d)) hr.1.le)]
  unfold leafMean oneMass
  have := hr.1
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul l q (by positivity) (by positivity)) (Nat.cast_nonneg n))
  exact le_of_eq (by ring)

theorem leaf_mean_below (hp : Valid p) (hs : Tendsto (leafShift d p) atTop atBot)
    (he : Tendsto (fun n : ℕ => (n:ℝ)^2 * p n) atTop atTop) :
    Tendsto (fun n => leafMean d n (p n)) atTop atTop := by
  obtain ⟨h0,hK⟩ := below_scale hp hs
  have h := hK.add h0
  rw [add_zero] at h
  apply tendsto_atTop_mono' _ _ ((leaf_proxy_bot hp hs he).const_mul_atTop
    (by positivity : 0 < exp (-1)/2))
  filter_upwards [hs.eventually (eventually_le_atBot 0),h.eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop 2] with n hl hc hn
  exact leaf_mean_lower d (hp n) hn (sub_nonpos.mp hl) (le_of_lt hc)
end RT
