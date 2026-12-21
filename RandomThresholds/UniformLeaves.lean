module

public import RandomThresholds.LeafCut

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {p : ℕ → ℝ} {d : Bool}

theorem twoPlus_below (hp : Valid p) (hs : Tendsto (leafShift d p) atTop atBot) :
    Tendsto (fun n => prob (edges d n) (p n) (twoPlus d)) atTop (𝓝 0) := by
  apply clip_limit p leafCut (fun n r => prob (edges d n) r (twoPlus d))
  · have e := isolates_diverge d (hp.min valid_cut) (cut_sparse d p) 0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
      (Eventually.of_forall fun n => (prob_bounds _ _ ((hp.min valid_cut).closed n) _).1) ?_
    exact Eventually.of_forall fun n => prob_mono _ _ ((hp.min valid_cut).closed n)
      fun _ _ h => (twoPlus_iff.mp h).2.le
  · have e := no_leaf_below (hp.max valid_cut) (cut_below hs) (cut_count p)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
      (Eventually.of_forall fun n => (prob_bounds _ _ ((hp.max valid_cut).closed n) _).1) ?_
    exact Eventually.of_forall fun n => prob_mono _ _ ((hp.max valid_cut).closed n)
      fun _ _ h => (twoPlus_iff.mp h).1

lemma leaf_realize (d : Bool) (l : Filter ℝ) (hl : l = atBot ∨ l = atTop ∨ ∃ c, l = 𝓝 c) :
    ∃ p, Valid p ∧ Tendsto (leafShift d p) atTop l := by
  apply realize_scaled (h := fun n => (b d:ℝ)*n) K_top _ l hl
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventual_gap a] with n hn
  have e : (1:ℝ) ≤ b d := by cases d <;> norm_num [b]
  linarith only [hn.1,mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) n)]

lemma reassemble_leaf (d : Bool) (f : ℕ → ℝ → ℝ)
    (left : ∀ q, Valid q → Tendsto (leafShift d q) atTop atBot →
      Tendsto (fun n => f n (q n)) atTop (𝓝 0))
    (right : ∀ q, Valid q → Tendsto (leafShift d q) atTop atTop →
      Tendsto (fun n => f n (q n)) atTop (𝓝 1))
    (mid : ∀ q, Valid q → ∀ c, Tendsto (leafShift d q) atTop (𝓝 c) →
      Tendsto (fun n => f n (q n)) atTop (𝓝 (F c)))
    (hp : Valid p) : Approx (fun n => f n (p n)) (fun n => F (leafShift d p n)) := by
  apply reassemble (fun n r => (b d:ℝ)*n*r - K n)
    (fun n r => f n r - F ((b d:ℝ)*n*r - K n)) (leaf_realize d) _ _ _ hp
  · intro q hq e
    have h := (left q hq e).sub (curveF.bot.comp e)
    rw [sub_self] at h
    exact h
  · intro q hq e
    have h := (right q hq e).sub (curveF.top.comp e)
    rw [sub_self] at h
    exact h
  · intro q hq c e
    have h := (mid q hq c e).sub ((curveF.cont.tendsto c).comp e)
    rw [sub_self] at h
    exact h

theorem twoPlus_uniform (d : Bool) (hp : Valid p) :
    Approx (fun n => prob (edges d n) (p n) (twoPlus d)) (fun n => F (leafShift d p n)) :=
  reassemble_leaf d (fun n r => prob (edges d n) r (twoPlus d))
    (fun _ h => twoPlus_below h) (fun _ h => twoPlus_above h)
    (fun _ h _ => twoPlus_window h) hp

lemma empty_vanish (hp : Valid p) (hs : Tendsto (shift false p) atTop atTop) :
    Tendsto (fun n : ℕ => (1-p n)^(n.choose 2)) atTop (𝓝 0) := by
  apply complete_zero hp.flip
  simp only [sub_sub_cancel]
  apply tendsto_atTop_mono' _ _ hs
  filter_upwards [eventually_gt_atTop 1] with n hn
  have h : (1:ℝ) < n := by exact_mod_cast hn
  simp only [shift,b,Bool.false_eq_true,ite_false,Nat.cast_one,one_mul]
  apply le_trans (sub_le_self _ (show 0 ≤ L n from (log_pos h).le))
  exact mul_le_mul_of_nonneg_right (by nlinarith) (hp n).1.le

lemma no_leaf_below_all (hp : Valid p) (hs : Tendsto (leafShift false p) atTop atBot) :
    Approx (fun n => prob (edges false n) (p n) (fun u => J false u = 0))
      (fun n : ℕ => (1-p n)^(n.choose 2)) := by
  apply clip_limit p leafCut (fun n r => prob (edges false n) r (fun u => J false u = 0) -
    (1-r)^(n.choose 2))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (cut_matching hp)
      (Eventually.of_forall fun n => (no_leaf_empty_bound n ((hp.min valid_cut).closed n)).1)
      (Eventually.of_forall fun n => (no_leaf_empty_bound n ((hp.min valid_cut).closed n)).2)
  · have e := no_leaf_below (hp.max valid_cut) (cut_below hs) (cut_count p)
    have g := complete_zero (hp.max valid_cut).flip (by simpa using cut_count p)
    have a := e.sub g
    rw [sub_zero] at a
    exact a

theorem no_leaf_uniform (hp : Valid p) :
    Approx (fun n => prob (edges false n) (p n) (fun u => J false u = 0))
      (fun n : ℕ => F (leafShift false p n) + (1-p n)^(n.choose 2)) := by
  have h := reassemble_leaf false
    (fun n r => prob (edges false n) r (fun u => J false u = 0) - (1-r)^(n.choose 2))
    (fun _ h => no_leaf_below_all h) (by
      intro q hq e
      have g := (no_leaf_above hq e).sub
        (empty_vanish hq (by rw [shift_eq_sum]; exact ll_top.atTop_add_atTop e))
      rw [sub_zero] at g
      exact g) (by
      intro q hq c e
      have g := (no_leaf_window hq e).sub
        (empty_vanish hq (by rw [shift_eq_sum]; exact ll_top.atTop_add e))
      rw [sub_zero] at g
      exact g) hp
  unfold Approx at *
  exact h.congr' (Eventually.of_forall fun n => by dsimp; ring)
end RT
