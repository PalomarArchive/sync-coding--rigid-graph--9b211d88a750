module

public import RandomThresholds.BandRate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

def slowRate (n : ℕ) := log (L n)/L n

lemma slowRate_zero : Tendsto slowRate atTop (𝓝 0) := by
  have h := K_ratio.sub (tendsto_const_nhds (x := (1:ℝ)))
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [log_top.eventually (eventually_gt_atTop 0)] with n hn
  change 0 < L n at hn
  unfold K slowRate
  field_simp
  ring

structure RateOrder (n : ℕ) : Prop where
  size : 100 ≤ n
  large : 1000000 ≤ L n
  ll : 10 ≤ log (L n)
  rem : L n^8*symRate n ≤ 1
  bulk : L n^4 ≤ n*(1/4:ℝ)

lemma rate_order_eventual : ∀ᶠ n in atTop, RateOrder n := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp scaled_log_top).const_mul (100^8)
  rw [mul_zero] at h
  filter_upwards [eventually_ge_atTop 100,log_top.eventually (eventually_ge_atTop 1000000),
    ll_top.eventually (eventually_ge_atTop 10),h.eventually (ge_mem_nhds zero_lt_one),bulk_quarter]
      with n hn hl he g b
  refine ⟨hn,hl,he,?_,b⟩
  apply le_trans _ g
  simp only [Function.comp_apply,symRate]
  exact le_of_eq (by ring)

variable {n : ℕ} {a b : ℝ}

lemma RateOrder.pos (h : RateOrder n) : 0 < L n := by linarith [h.large]

lemma RateOrder.hn (h : RateOrder n) : 0 < (n:ℝ) := by have := h.size; positivity

lemma RateOrder.inv (h : RateOrder n) : 1/(n:ℝ) ≤ symRate n :=
  symRate_inv (by have := h.size; omega) h.large

lemma RateOrder.pow (h : RateOrder n) {k : ℕ} (hk : k ≤ 8) :
    L n^k * symRate n ≤ 1 :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [h.large] : 1 ≤ L n) hk)
    (symRate_pos n).le).trans h.rem

lemma RateOrder.small (h : RateOrder n) : symRate n ≤ 1/L n := by
  rw [le_div_iff₀ h.pos,mul_comm]
  simpa only [pow_one] using h.pow (by decide : 1 ≤ 8)

lemma RateOrder.scale (h : RateOrder n) : 1/L n ≤ slowRate n :=
  div_le_div_of_nonneg_right (by linarith [h.ll]) h.pos.le

lemma RateOrder.slow_pos (h : RateOrder n) : 0 < slowRate n :=
  lt_of_lt_of_le (one_div_pos.mpr h.pos) h.scale

lemma RateOrder.big (h : RateOrder n) : 48*L n ≤ L n^4 := by
  have l := h.large
  have a : L n^2 ≤ L n^4 := pow_le_pow_right₀ (by linarith) (by decide)
  nlinarith

lemma RateOrder.loggap (h : RateOrder n) : K n ≤ 2*L n := by
  unfold K
  linarith [log_le_sub_one_of_pos h.pos]

lemma RateOrder.tiny (h : RateOrder n) : 100000 * L n^3 * symRate n ≤ 1 := by
  have g := h.pow (by decide : 4 ≤ 8)
  have l := h.pos
  linarith only [g,mul_le_mul_of_nonneg_right h.large
    (mul_nonneg (pow_nonneg l.le 3) (symRate_pos n).le),symRate_pos n]

lemma exp_negative_diff (a b : ℝ) :
    |exp (-a)-exp (-b)| ≤ |a-b| * exp (-(min a b)) := by
  have f {u v : ℝ} (e : u ≤ v) :
      |exp (-u)-exp (-v)| ≤ |u-v| * exp (-(min u v)) := by
    rw [min_eq_left e,abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg e))),
      abs_of_nonpos (sub_nonpos.mpr e)]
    have g := mul_le_mul_of_nonneg_right (add_one_le_exp (u-v)) (exp_pos (-u)).le
    rw [← exp_add,show u-v + -u = -v by ring] at g
    linarith
  rcases le_total a b with h|h
  · exact f h
  · rw [abs_sub_comm,abs_sub_comm a,min_comm]; exact f h

lemma exp_neg_bound (ha : 0 < a) : exp (-a) ≤ 1/a := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le ha (by linarith only [add_one_le_exp a])

end RT
