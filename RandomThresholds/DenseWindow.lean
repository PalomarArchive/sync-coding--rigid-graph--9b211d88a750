module

public import RandomThresholds.Endpoints
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

noncomputable section
namespace RT
open Real Filter Topology

variable {a : ℝ} {p : ℕ → ℝ}

lemma powers_limit {m : ℕ → ℕ} (hp : Valid p) (h1 : Tendsto p atTop (𝓝 1))
    (h : Tendsto (fun n => (m n:ℝ)*(1-p n)) atTop (𝓝 a)) :
    Tendsto (fun n => p n ^ m n) atTop (𝓝 (exp (-a))) := by
  have l := h.neg.div h1 (by norm_num)
  rw [div_one] at l
  have hl : Tendsto (fun n => (m n:ℝ)*log (p n)) atTop (𝓝 (-a)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l h.neg ?_ ?_
    · apply Eventually.of_forall
      intro n
      have e := (hp n).1
      have g := log_le_sub_one_of_pos (inv_pos.mpr e)
      rw [log_inv] at g
      have b := mul_le_mul_of_nonneg_right g e.le
      rw [sub_mul,inv_mul_cancel₀ e.ne',one_mul] at b
      rw [Pi.div_apply,div_le_iff₀ e,mul_assoc]
      linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) (m n))]
    · apply Eventually.of_forall
      intro n
      linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (hp n).1)
        (Nat.cast_nonneg (α := ℝ) (m n))]
  refine hl.rexp.congr' (Eventually.of_forall fun n => ?_)
  rw [exp_nat_mul,exp_log (hp n).1]

lemma scaled_vanish (h : Tendsto (fun n : ℕ => (n:ℝ)^2*(1-p n)) atTop (𝓝 a)) :
    Tendsto (t p) atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^3*(1-p n)^2) atTop (𝓝 0) := by
  have inv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have ht : Tendsto (t p) atTop (𝓝 0) := by
    have hs := h.mul inv
    rw [mul_zero] at hs
    apply hs.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold t
    have he : (n:ℝ) ≠ 0 := by positivity
    field_simp
  refine ⟨ht,?_,?_⟩
  · have hs := (tendsto_const_nhds (x := (1:ℝ))).sub (ht.mul inv)
    rw [mul_zero,sub_zero] at hs
    apply hs.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold t
    have he : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · have hs := h.mul ht
    rw [mul_zero] at hs
    exact hs.congr' (Eventually.of_forall fun n => by unfold t; ring)

theorem complete_limit (hp : Valid p)
    (h : Tendsto (fun n : ℕ => (n:ℝ)^2*(1-p n)) atTop (𝓝 a)) :
    Tendsto (fun n => p n^(n.choose 2)) atTop (𝓝 (exp (-a/2))) := by
  have e := scaled_vanish h
  rw [neg_div]
  apply powers_limit hp e.2.1
  have g := (h.sub e.1).div_const 2
  rw [sub_zero] at g
  exact g.congr' (Eventually.of_forall fun n => by dsimp only; rw [Nat.cast_choose_two]; unfold t; ring)

theorem dense_graph_window (hp : Valid p)
    (h : Tendsto (fun n : ℕ => (n:ℝ)^2*(1-p n)) atTop (𝓝 a)) :
    Tendsto (fun n => law false n (p n) Core) atTop (𝓝 (exp (-a/2))) :=
  (dense_graph_approx hp (scaled_vanish h).2.2).limit.mpr (complete_limit hp h)

lemma complete_zero (hp : Valid p)
    (h : Tendsto (fun n : ℕ => (n:ℝ)^2*(1-p n)) atTop atTop) :
    Tendsto (fun n => p n^(n.choose 2)) atTop (𝓝 0) := by
  have h' := tendsto_exp_neg_atTop_nhds_zero.comp (h.atTop_mul_const (by norm_num : (0:ℝ) < 1/4))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (Eventually.of_forall fun n => pow_nonneg (hp n).1.le _) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [Function.comp_apply]
  rw [← exp_log (pow_pos (hp n).1 (n.choose 2)),log_pow,exp_le_exp]
  have hs := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (hp n).1)
    (Nat.cast_nonneg (α := ℝ) (n.choose 2))
  apply hs.trans
  rw [Nat.cast_choose_two]
  have ge : (2:ℝ) ≤ n := by exact_mod_cast hn
  have g := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr ge))
    (sub_nonneg.mpr (hp n).2.le)
  linarith only [g]

theorem dense_graph_zero (hp : Valid p)
    (h : Tendsto (fun n : ℕ => (n:ℝ)^2*(1-p n)) atTop atTop)
    (g : Tendsto (fun n : ℕ => (n:ℝ)^3*(1-p n)^2) atTop (𝓝 0)) :
    Tendsto (fun n => law false n (p n) Core) atTop (𝓝 0) :=
  (dense_graph_approx hp g).limit.mpr (complete_zero hp h)
end RT
