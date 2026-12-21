module

public import RandomThresholds.SparseSymmetry
public import RandomThresholds.Reduction

@[expose] public section
noncomputable section
namespace RT
open Real Filter Finset Equiv Topology

lemma weight_tiny : ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, (n:ℝ)*p ≤ 24*L n →
    p*(weightScale n)^2 ≤ 1/100 := by
  have e := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (log_top.atTop_mul_const (by norm_num : (0:ℝ)<1/3))
  filter_upwards [e.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/7200)),
      eventually_gt_atTop 0] with n he hn
  intro p hp
  change (L n * (1/3))^1 * exp (-(L n * (1/3))) < 1/7200 at he
  have eq : (weightScale n)^2 = (n:ℝ)*exp (-(L n * (1/3))) := by
    rw [weightScale,sq,← exp_add,show L n/3+L n/3 = L n + -(L n*(1/3)) by ring,exp_add,
      show exp (L n) = (n:ℝ) from exp_log (by positivity)]
  rw [eq]
  linarith only [he,mul_le_mul_of_nonneg_right hp (exp_pos (-(L n * (1/3)))).le]

lemma geom_tail {x : ℕ → ℝ} (h : Tendsto x atTop atTop) :
    Tendsto (fun n => exp (-(x n))/(1-exp (-(x n)))) atTop (𝓝 0) := by
  have u := tendsto_exp_neg_atTop_nhds_zero.comp h
  have g := u.div ((tendsto_const_nhds (x := (1:ℝ))).sub u) (by simp)
  rw [zero_div] at g
  exact g

lemma scaled_log_top : Tendsto (fun n => L n / 100) atTop atTop := by
  simpa [div_eq_mul_inv] using log_top.atTop_mul_const (by norm_num : (0:ℝ) < 100⁻¹)

/-- There are asymptotically no nonidentity automorphisms when there is at most
    one isolated vertex. The edge and arc models are treated directly. -/
theorem residual_vanish (d : Bool) {p : ℕ → ℝ} (hp : Valid p)
    (hs : ∀ᶠ n in atTop, p n ≤ 3/4) :
    Tendsto (fun n => law d n (p n) ResidualSym) atTop (𝓝 0) := by
  have low := curveA.bot.comp (tendsto_neg_atTop_atBot.comp scaled_log_top)
  have sparse := (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).add (geom_tail scaled_log_top)
  rw [zero_add] at sparse
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => lt_of_lt_of_le ha (prob_bounds _ _ (hp.closed n) _).1
  intro a ha
  have half : 0 < a/2 := by positivity
  filter_upwards [hs,weight_tiny,eventually_ge_atTop 100,
    log_top.eventually (eventually_ge_atTop 200),low.eventually (gt_mem_nhds half),
    (few_uniform d hp).close half,sparse.eventually (gt_mem_nhds ha),
    (geom_tail log_top).eventually (gt_mem_nhds ha)] with n hn hW ng hl hlo hF hsp hcen
  change 200 ≤ L n at hl
  by_cases hd : 99/100*L n ≤ (b d:ℝ)*n*p n
  · by_cases hu : (n:ℝ)*p n ≤ 24*L n
    · exact lt_of_le_of_lt (sparse_residual_bound d (hp.closed n) ng hl hd (hW _ hu)) hsp
    · have g : 6*L n ≤ (n:ℝ)*p n*(1-p n) := by
        have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hp n).1.le
        linarith only [hu,mul_le_mul_of_nonneg_left hn nn]
      have sub : law d n (p n) ResidualSym ≤ law d n (p n) (fun R => ¬Asym R) :=
        prob_mono _ _ (hp.closed n) (fun _ _ h => h.2)
      exact lt_of_le_of_lt (sub.trans (central_asym_bound d (hp.closed n) (by omega) g)) hcen
  · have sub : law d n (p n) ResidualSym ≤ law d n (p n) FewIsolates :=
      prob_mono _ _ (hp.closed n) (fun _ _ h => h.1)
    have e : shift d p n ≤ -(L n / 100) := by unfold shift; linarith only [hd]
    change A (-(L n/100)) < a/2 at hlo
    linarith only [sub,curveA.mono e,hlo,hF.2]

theorem asym_formula (d : Bool) {p : ℕ → ℝ} (hp : Valid p) :
    Approx (fun n => law d n (p n) Asym) (fun n => A ((b d:ℝ)*z p n - L n)) := by
  apply (asym_iff_residual d hp).mpr
  apply residual_vanish d (small_valid hp)
  apply Eventually.of_forall
  intro n
  unfold small
  rcases le_total (p n) (1-p n) with e|e
  · rw [min_eq_left e]; linarith
  · rw [min_eq_right e]; linarith

theorem graph_asymmetry {p : ℕ → ℝ} (hp : Valid p) :
    Approx (fun n => law false n (p n) Asym) (fun n => A (z p n - L n)) := by
  simpa [b] using asym_formula false hp

theorem digraph_asymmetry {p : ℕ → ℝ} (hp : Valid p) :
    Approx (fun n => law true n (p n) Asym) (fun n => A (2*z p n - L n)) := by
  simpa [b] using asym_formula true hp

/-- These are precisely the two core estimates of the manuscript. -/
structure CoreEstimates (p : ℕ → ℝ) : Prop where
  graph : Approx (fun n => law false n (p n) Core)
    (fun n => F (z p n - K n) + p n^(n.choose 2))
  digraph : Approx (fun n => law true n (p n) Core)
    (fun n => F (x p n) * Dcore (t p n))

theorem marginals_of_cores {p : ℕ → ℝ} (hp : Valid p) (h : CoreEstimates p) :
    Marginals p :=
  ⟨graph_asymmetry hp,digraph_asymmetry hp,h.graph,h.digraph⟩

theorem main_iff_cores : MainTheorem ↔ ∀ p, Valid p → CoreEstimates p := by
  rw [main_iff]
  exact ⟨fun h p hp => ⟨(h p hp).gu,(h p hp).du⟩,fun h p hp => marginals_of_cores hp (h p hp)⟩

theorem graph_rigidity_of_core (hp : Valid p)
    (h : Approx (fun n => law false n (p n) Core) (fun n => F (z p n - K n) + p n^(n.choose 2))) :
    Approx (fun n => law false n (p n) Rigid) (fun n => F (z p n - K n)) :=
  graph_rigidity_from_pair hp (graph_asymmetry hp) h

theorem digraph_rigidity_of_core (hp : Valid p)
    (h : Approx (fun n => law true n (p n) Core) (fun n => F (x p n) * Dcore (t p n))) :
    Approx (fun n => law true n (p n) Rigid) (fun n => F (x p n) * A (y p n)) :=
  digraph_rigidity_from_pair hp (digraph_asymmetry hp) h
end RT
