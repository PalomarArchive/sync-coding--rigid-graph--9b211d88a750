module

public import RandomThresholds.SparseTransfer
public import RandomThresholds.UniformDigons

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

def bulkCut (n : ℕ) : ℝ :=
  if 0 < L n^4 / n ∧ L n^4 / n < 1/2 then L n^4 / n else 1/2

lemma bulk_valid : Valid bulkCut := by
  intro n
  unfold bulkCut
  split
  · rename_i h
    exact ⟨h.1,by linarith [h.2]⟩
  · norm_num

lemma bulk_eventually : ∀ᶠ n : ℕ in atTop, bulkCut n < 1/2 ∧ n*bulkCut n = L n^4 := by
  filter_upwards [eventually_gt_atTop 1,log_top.eventually (eventually_gt_atTop 0),
    (logpow_small 4).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn h g
  have e : 0 < L n := h
  have a : 0 < L n^4 / n ∧ L n^4 / n < 1/2 := ⟨by positivity,g⟩
  rw [bulkCut,ite_eq_left a,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  exact ⟨a.2,rfl⟩

lemma bulk_above : Tendsto (fun n => L n^4-K n) atTop atTop := by
  apply tendsto_atTop_mono' _ _ log_top
  filter_upwards [log_top.eventually (eventually_ge_atTop 3)] with n hn
  have e : 3 ≤ L n := hn
  have a : L n^2 ≤ L n^4 := pow_le_pow_right₀ (by linarith) (by decide)
  unfold K
  nlinarith [log_le_sub_one_of_pos (show 0<L n by linarith)]

lemma bulk_top : Tendsto (fun n => L n^4) atTop atTop := by
  have a := bulk_above.atTop_add_atTop K_top
  simpa using a

lemma min_to_top {f g : ℕ → ℝ} (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop) :
    Tendsto (fun n => min (f n) (g n)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [hf.eventually (eventually_ge_atTop a),hg.eventually (eventually_ge_atTop a)]
    with n hn gn
  exact le_min hn gn

variable {p : ℕ → ℝ}

lemma dense_x_top (h : ∀ᶠ n in atTop, 1/2 ≤ p n) : Tendsto (x p) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (linear_above_K zero_lt_one)
  filter_upwards [h] with n hn
  unfold x
  linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) n)]

lemma mutual_bulk (hp : Valid p) (h : ∀ᶠ n in atTop, 1/2 ≤ p n)
    (g : ∀ᶠ n in atTop, L n^4 ≤ t p n) :
    Tendsto (fun n => z (mutualRate p) n - K n) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (min_to_top (linear_above_K (by norm_num : (0:ℝ)<1/4)) bulk_above)
  filter_upwards [h,g] with n hn gn
  simp only [z,mutualRate,t] at gn ⊢
  rcases le_total (p n^2) (1-p n^2) with a|a
  · rw [min_eq_left a]
    apply (min_le_left _ _).trans
    have e : 1/4 ≤ p n^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) n)]
  · rw [min_eq_right a]
    apply (min_le_right _ _).trans
    have e : 1-p n ≤ 1-p n^2 := by nlinarith [(hp n).2]
    linarith only [gn,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) n)]

theorem digraph_bulk (hp : Valid p) (h : ∀ᶠ n in atTop, 1/2 ≤ p n)
    (g : ∀ᶠ n in atTop, L n^4 ≤ t p n) (hg : GraphCoreLaw (mutualRate p)) :
    Tendsto (fun n => law true n (p n) Core) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hg.above hp.mutualRate (mutual_bulk hp h g)) tendsto_const_nhds
    (Eventually.of_forall fun n => (core_transfer n (hp.closed n)).2)
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).2)

theorem directed_high (hp : Valid p) (h : ∀ᶠ n in atTop, 1/2 ≤ p n)
    (g : ∀ᶠ n in atTop, t p n ≤ L n^4) : DirectedCoreLaw p := by
  apply (dense_core_uniform hp g).chain
  have e := bounded_product (a := fun n => Dcore (t p n))
    (fun n => ⟨(dc_pos _).le,dc_le (mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr (hp n).2).le)⟩)
    (curveF.top.comp (dense_x_top h))
  simpa only [Function.comp_apply,mul_comm (Dcore _)] using e

theorem directed_middle (hp : Valid p) (h : ∀ᶠ n in atTop, 1/2 ≤ p n)
    (g : ∀ᶠ n in atTop, L n^4 ≤ t p n) (hg : GraphCoreLaw (mutualRate p)) :
    DirectedCoreLaw p := by
  have e := dc_top.comp (tendsto_atTop_mono' _ g bulk_top)
  have l := (curveF.top.comp (dense_x_top h)).mul e
  rw [one_mul] at l
  have a := (digraph_bulk hp h g hg).sub l
  rw [sub_self] at a
  exact a
end RT
