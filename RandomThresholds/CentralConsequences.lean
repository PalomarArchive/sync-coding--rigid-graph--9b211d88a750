module

public import RandomThresholds.CentralLeft

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {p : ℕ → ℝ}

lemma GraphCoreLaw.of_one (hp : Valid p)
    (h : Tendsto (fun n => law false n (p n) Core) atTop (𝓝 1)) : GraphCoreLaw p := by
  apply (graph_core_iff_residual hp).mpr
  have e := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_self] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [graph_residual_eq hn]
  exact sub_le_sub (prob_bounds _ _ (hp.closed n) _).2 le_rfl

theorem central_graph_law (hp : Valid p) (h : ∀ᶠ n in atTop, L n^4 ≤ z p n) :
    GraphCoreLaw p := GraphCoreLaw.of_one hp (central_graph_core hp h)

lemma central_offset (h : ∀ᶠ n in atTop, L n^4 ≤ z p n) :
    Tendsto (fun n => z p n - K n) atTop atTop := by
  apply tendsto_atTop_mono' _ _ bulk_above
  filter_upwards [h] with n hn
  exact sub_le_sub hn le_rfl

theorem central_graph_rigid (hp : Valid p) (h : ∀ᶠ n in atTop, L n^4 ≤ z p n) :
    Tendsto (fun n => law false n (p n) Rigid) atTop (𝓝 1) :=
  (graph_rigidity_of_core hp (central_graph_law hp h)).limit.mpr
    (curveF.top.comp (central_offset h))

lemma bulk_quarter : ∀ᶠ n : ℕ in atTop, L n^4 ≤ (n:ℝ)*(1/4) := by
  filter_upwards [eventually_gt_atTop 0,
    (logpow_small 4).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with n hn e
  rw [mul_comm]
  exact ((div_lt_iff₀ (by positivity : (0:ℝ)<n)).mp e).le

theorem mutual_central (hp : Valid p) (h : ∀ᶠ n in atTop, 1/2 ≤ p n)
    (g : ∀ᶠ n in atTop, L n^4 ≤ t p n) : GraphCoreLaw (mutualRate p) := by
  apply central_graph_law hp.mutualRate
  filter_upwards [h,g,bulk_quarter] with n hn gn e
  rw [z,mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  apply le_min
  · exact e.trans (mul_le_mul_of_nonneg_left (by unfold mutualRate; nlinarith) (Nat.cast_nonneg _))
  · exact gn.trans (mul_le_mul_of_nonneg_left (by unfold mutualRate; nlinarith [(hp n).2])
      (Nat.cast_nonneg _))

theorem directed_dense_law (hp : Valid p) (h : ∀ᶠ n in atTop, 1/2 ≤ p n) : DirectedCoreLaw p := by
  apply directed_right hp h
  apply mutual_central (hp.min denseCut_valid)
  · filter_upwards [h,bulk_eventually] with n hn e
    exact le_min hn (by unfold denseCut; linarith only [e.1])
  · filter_upwards [bulk_eventually] with n e
    rw [t,← e.2]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have a : (p ⊓ denseCut) n ≤ 1-bulkCut n := min_le_right (p n) (denseCut n)
    linarith

theorem directed_dense_core (hp : Valid p) (h : ∀ᶠ n in atTop, 1/2 ≤ p n) :
    Approx (fun n => law true n (p n) Core) (fun n => Dcore (t p n)) := by
  apply Approx.chain (directed_dense_law hp h)
  have a := bounded_product (a := fun n => Dcore (t p n))
    (fun n => ⟨(dc_pos _).le,dc_le (mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr (hp n).2).le)⟩)
    (curveF.top.comp (dense_x_top h))
  unfold Approx at *
  have g := a.neg
  rw [neg_zero] at g
  exact g.congr' (Eventually.of_forall fun n => by simp only [Function.comp_apply];ring)

theorem directed_dense_rigid (hp : Valid p) (h : ∀ᶠ n in atTop, 1/2 ≤ p n) :
    Approx (fun n => law true n (p n) Rigid) (fun n => A (y p n)) := by
  apply Approx.chain (digraph_rigidity_of_core hp (directed_dense_law hp h))
  have a := bounded_product (a := fun n => A (y p n))
    (fun n => ⟨(curveA.pos _).le,(curveA.lt _).le⟩)
    (curveF.top.comp (dense_x_top h))
  unfold Approx at *
  have g := a.neg
  rw [neg_zero] at g
  exact g.congr' (Eventually.of_forall fun n => by simp only [Function.comp_apply];ring)

theorem directed_large_law (hp : Valid p) (h : ∀ᶠ n in atTop, L n^4 ≤ n*p n) : DirectedCoreLaw p := by
  apply directed_clip (q := halfRate)
  · have l : ∀ᶠ n in atTop, (p ⊓ halfRate) n ≤ 1/2 := Eventually.of_forall fun _ => min_le_right _ _
    have hv := hp.min half_valid
    apply directed_left hv l
    apply central_graph_law hv.underRate
    filter_upwards [h,l,bulk_quarter] with n hn he g
    rw [z,mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
    apply le_min
    · have a : L n^4 ≤ n * (p ⊓ halfRate) n := by
        change L n^4 ≤ n * min (p n) (1/2)
        rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
        exact le_min hn (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact a.trans (mul_le_mul_of_nonneg_left
        (by unfold underRate; nlinarith [(hv n).1]) (Nat.cast_nonneg _))
    · exact g.trans (mul_le_mul_of_nonneg_left (by unfold underRate; nlinarith) (Nat.cast_nonneg _))
  · exact directed_dense_law (hp.max half_valid) (Eventually.of_forall fun n =>
      le_max_right (p n) (halfRate n))
end RT
