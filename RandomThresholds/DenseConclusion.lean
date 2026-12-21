module

public import RandomThresholds.DenseLarge

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {p : ℕ → ℝ}

theorem dense_retractions : DenseRetractions := by
  intro p hp hs
  have e := (goodLocal_failure hp.flip hs).add (block_failure_zero hp.flip hs denseBlock)
  rw [zero_add] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  filter_upwards [eventually_ge_atTop 12] with n hn
  apply le_trans _ (prob_or_le _ (hp.flip.closed n) _ _)
  rw [← prob_compl]
  apply prob_mono _ _ (hp.closed n)
  intro u _ hu
  apply or_iff_not_imp_left.mpr
  intro h
  apply dense_noncore hn (not_not.mp h) hu.1.2
  rw [net_comp,comp_invol net_loop]
  exact hu.2

theorem main_iff_sparse : MainTheorem ↔ SparseRetractions := by
  rw [main_iff_bands]
  exact and_iff_left dense_retractions

theorem graph_dense_law (hp : Valid p) (h : ∀ᶠ n in atTop, t p n ≤ L n^4) :
    GraphCoreLaw p := by
  apply dense_graph_of_band dense_retractions hp
  filter_upwards [h,bulk_eventually,eventually_gt_atTop 0] with n hn e pos
  have a : 1-p n ≤ bulkCut n := le_of_mul_le_mul_left (hn.trans e.2.ge)
    (by positivity : (0:ℝ)<n)
  unfold denseCut
  linarith

theorem graph_large_law (hp : Valid p) (h : ∀ᶠ n in atTop, L n^4 ≤ n*p n) :
    GraphCoreLaw p := by
  apply graph_clip (q := denseCut)
  · apply central_graph_law (hp.min denseCut_valid)
    filter_upwards [h,bulk_eventually,eventually_gt_atTop 0] with n hn e pos
    have l : bulkCut n ≤ p n := le_of_mul_le_mul_left (e.2.le.trans hn)
      (by positivity : (0:ℝ)<n)
    rw [z,← e.2]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    change bulkCut n ≤ min (min (p n) (1-bulkCut n)) (1-min (p n) (1-bulkCut n))
    exact le_min (le_min l (by linarith only [e.1]))
      (by linarith only [min_le_right (p n) (1-bulkCut n)])
  · exact dense_graph_of_band dense_retractions (hp.max denseCut_valid)
      (Eventually.of_forall fun _ => le_max_right _ _)

theorem graph_dense_rigid (hp : Valid p) (h : ∀ᶠ n in atTop, t p n ≤ L n^4) :
    Approx (fun n => law false n (p n) Rigid) (fun n => F (z p n-K n)) :=
  graph_rigidity_of_core hp (graph_dense_law hp h)

theorem graph_dense_window (hp : Valid p) {c : ℝ}
    (h : Tendsto (fun n => t p n-K n) atTop (𝓝 c)) :
    Tendsto (fun n => law false n (p n) Core) atTop (𝓝 (F c)) ∧
    Tendsto (fun n => law false n (p n) Rigid) atTop (𝓝 (F c)) := by
  have ht : ∀ᶠ n in atTop, t p n ≤ L n^4 := by
    filter_upwards [h.eventually (gt_mem_nhds (show c<c+1 by linarith)),
      bulk_above.eventually (eventually_ge_atTop (c+1))] with n a b
    change t p n - K n < c+1 at a
    change c+1 ≤ L n^4-K n at b
    linarith
  have hs : Tendsto (fun n => z p n - K n) atTop (𝓝 c) := by
    apply h.congr'
    filter_upwards [ht,bulk_quarter,eventually_gt_atTop 1] with n a b hn
    have e := le_of_mul_le_mul_left (a.trans b) (by positivity : (0:ℝ)<n)
    rw [z,min_eq_right (show 1-p n ≤ p n by linarith)]
    rfl
  have he := curveF.cont.tendsto c |>.comp hs
  have hz := empty_vanish hp.flip (by
    rw [shift_eq_sum]
    have hh : Tendsto (leafShift false (fun n => 1-p n)) atTop (𝓝 c) := by
      unfold leafShift
      simpa only [sizeMean,b,Bool.false_eq_true,ite_false,Nat.cast_one,one_mul,t] using h
    exact ll_top.atTop_add hh)
  simp only [sub_sub_cancel] at hz
  have e := he.add hz
  rw [add_zero] at e
  have g := graph_dense_law hp ht
  unfold GraphCoreLaw at g
  exact ⟨g.limit.mpr e,(graph_dense_rigid hp ht).limit.mpr he⟩
end RT
