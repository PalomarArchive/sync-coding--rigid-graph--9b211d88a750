module

public import RandomThresholds.DirectedLeaf

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {p : ℕ → ℝ}

lemma rare_core_large (hp : Valid p) {a : ℝ}
    (ha : ∀ᶠ n in atTop, a ≤ shift true p n) :
    Tendsto (fun n => prob (edges true n) (p n) rareCore) atTop (𝓝 0) := by
  have h : ∀ᶠ n : ℕ in atTop, L n ≤ 5 * (n:ℝ)*p n / 2 := by
    filter_upwards [ha,log_top.eventually (eventually_ge_atTop (-5*a))] with n e l
    norm_num [shift,b] at e
    linarith only [e,show -5*a ≤ L n from l]
  have up : Tendsto (fun n : ℕ => n*p n/2) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (log_top.atTop_div_const (by norm_num : (0:ℝ)<5))
    filter_upwards [h] with n hn
    linarith only [hn]
  have lim := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp up).const_mul (4*exp 6)
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  filter_upwards [h,eventually_ge_atTop 2] with n he hn
  apply (rare_core_bound hn (hp.closed n)).trans
  have g : (n:ℝ)*(1-p n)^(3*(n-2)) ≤ exp 6 * exp (-(n*p n/2)) := by
    have pos : (0:ℝ)<n := by positivity
    rw [← exp_log pos,← exp_log (pow_pos (sub_pos.mpr (hp n).2) (3*(n-2))),
      ← exp_add,← exp_add,exp_le_exp,log_pow,exp_log pos]
    have e := mul_le_mul_of_nonneg_left (log_absent (hp n)).2
      (Nat.cast_nonneg (α := ℝ) (3*(n-2)))
    simp only [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_ofNat] at e ⊢
    unfold L at he
    linarith only [he,e,(hp n).2]
  simp only [Function.comp_apply,pow_one]
  linarith only [mul_le_mul_of_nonneg_left g (mul_nonneg (Nat.cast_nonneg n) (hp n).1.le)]

theorem rare_core_vanish (hp : Valid p) :
    Tendsto (fun n => prob (edges true n) (p n) rareCore) atTop (𝓝 0) := by
  apply reassemble (fun n r => (b true:ℝ)*n*r-L n)
    (fun n r => prob (edges true n) r rareCore) (shift_realize true) _ _ _ hp
  · intro q hq e
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (isolates_diverge true hq e 0)
      (Eventually.of_forall fun n => (prob_bounds _ _ (hq.closed n) _).1) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    apply prob_mono _ _ (hq.closed n)
    intro u _ h
    change NumIsolates (net true u) ≤ 0
    rw [Nat.le_zero,NumIsolates,card_eq_zero,eq_empty_iff_forall_notMem]
    exact fun i hi => core_no_iso hn net_loop h.1 i (mem_filter.mp hi).2
  · intro q hq e
    exact rare_core_large hq (a := 0) (e.eventually (eventually_ge_atTop 0))
  · intro q hq c e
    exact rare_core_large hq (a := c-1)
      (e.eventually (le_mem_nhds (show c-1 < c by linarith)))

lemma x_leaf (p : ℕ → ℝ) : x p = leafShift true p := by
  funext n
  simp [x,leafShift,sizeMean,b]

lemma digraph_upper_aux (hp : Valid p) :
    Approx (fun n => prob (edges true n) (p n) (twoPlus true) +
      prob (edges true n) (p n) rareCore) (fun n => F (x p n)) := by
  have e := twoPlus_uniform true hp
  unfold Approx at *
  have g := e.add (rare_core_vanish hp)
  rw [add_zero] at g
  rw [x_leaf]
  exact g.congr' (Eventually.of_forall fun n => by dsimp; ring)

lemma digraph_upper_finite (n : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    law true n r Core ≤ prob (edges true n) r (twoPlus true) + prob (edges true n) r rareCore := by
  apply le_trans _ (prob_or_le _ hr _ _)
  exact prob_mono _ _ hr fun u _ h => or_iff_not_imp_left.mpr fun e => ⟨h,e⟩

theorem digraph_upper_sparse (hp : Valid p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, law true n (p n) Core ≤ F (x p n) + ε := by
  filter_upwards [(digraph_upper_aux hp).close he] with n h
  linarith only [h.2,digraph_upper_finite n (hp.closed n)]

theorem digraph_core_below (hp : Valid p) (hs : Tendsto (x p) atTop atBot) :
    Tendsto (fun n => law true n (p n) Core) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((digraph_upper_aux hp).limit.mpr (curveF.bot.comp hs))
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1)
    (Eventually.of_forall fun n => digraph_upper_finite n (hp.closed n))
end RT
