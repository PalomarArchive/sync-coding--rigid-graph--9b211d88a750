module

public import RandomThresholds.ThinImages
public import RandomThresholds.Oscillation

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℕ → ℝ}

lemma sparse_witness {r : ℝ} (hr : 0 ≤ r) (hh : 1 ≤ colorParam n)
    {u : Finset (Edge n)} (h : twoPlus false u ∧ ¬Core (net false u)) :
    ¬GoodLocal u ∨ BlockFailure (sparseBlock n) u ∨ CutFailure r u ∨
      ¬ThinImage r (colorParam n) u ∨ BigIndependent (colorParam n) u := by
  obtain ⟨f,hf⟩ := not_not.mp (mt core_iff_no_retraction.mpr h.2)
  by_cases a : GoodLocal u
  · right
    by_cases b : BlockFailure (sparseBlock n) u
    · exact Or.inl b
    right
    by_cases c : CutFailure r u
    · exact Or.inl c
    right
    apply or_iff_not_imp_left.mpr
    intro g
    exact small_image_independent (not_not.mp g) hr hh hf (sparse_image_small a hf h.1 b c)
  · exact Or.inl a

theorem sparse_noncore_zero (hp : Valid p) (hs : ∀ᶠ n in atTop, Band n (p n)) :
    Tendsto (fun n => prob (edges false n) (p n)
      (fun u => twoPlus false u ∧ ¬Core (net false u))) atTop (𝓝 0) := by
  have a := goodLocal_failure hp hs
  have b := block_failure_zero hp hs sparseBlock
  have c := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have d := thin_image_zero hp hs
  have e := independent_zero hp hs
  have g := a.add (b.add (c.add (d.add e)))
  simp only [add_zero] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  filter_upwards [color_top.eventually (eventually_ge_atTop 1)] with n h
  change (1:ℝ) ≤ colorParam n at h
  have step := prob_mono (edges false n) (p n) (hp.closed n)
    (A := fun u => twoPlus false u ∧ ¬ Core (net false u))
    (fun u _ hu => sparse_witness (hp.closed n).1 (by exact_mod_cast h) hu)
  apply step.trans
  apply (prob_or_le _ (hp.closed n) _ _).trans
  apply add_le_add le_rfl
  apply (prob_or_le _ (hp.closed n) _ _).trans
  apply add_le_add le_rfl
  apply (prob_or_le _ (hp.closed n) _ _).trans
  apply add_le_add (cut_failure_bound n (hp.closed n))
  exact prob_or_le _ (hp.closed n) _ _

theorem sparse_retractions : SparseRetractions := by
  intro p hp hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (sparse_noncore_zero hp hs)
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  exact Eventually.of_forall fun n => prob_mono _ _ (hp.closed n) fun _ _ h => ⟨h.1.1,h.2⟩

/-- The six marginal formulas for every sequence in the open unit interval. -/
theorem main_theorem : MainTheorem := main_iff_sparse.mpr sparse_retractions

theorem formulas (hp : Valid p) : Formulas p := main_theorem p hp

theorem marginals (hp : Valid p) : Marginals p := (formulas hp).toMarginals

theorem core_estimates (hp : Valid p) : CoreEstimates p :=
  ⟨(formulas hp).gu,(formulas hp).du⟩

theorem graph_core (hp : Valid p) :
    Approx (fun n => law false n (p n) Core)
      (fun n => F (z p n - K n) + p n^(n.choose 2)) := (formulas hp).gu

theorem digraph_core (hp : Valid p) :
    Approx (fun n => law true n (p n) Core)
      (fun n => F (x p n) * Dcore (t p n)) := (formulas hp).du

theorem graph_rigid_law (hp : Valid p) :
    Approx (fun n => law false n (p n) Rigid) (fun n => F (z p n - K n)) := (formulas hp).gr

theorem digraph_rigid_law (hp : Valid p) :
    Approx (fun n => law true n (p n) Rigid) (fun n => F (x p n) * A (y p n)) := (formulas hp).dr

theorem thresholds (hp : Valid p) :
    Threshold (fun n => law false n (p n) Asym) (fun n => z p n - L n) ∧
    Threshold (fun n => law true n (p n) Asym) (fun n => 2*z p n - L n) ∧
    Threshold (fun n => law false n (p n) Rigid) (fun n => z p n - K n) ∧
    Threshold (fun n => law true n (p n) Rigid) (fun n => min (x p n) (y p n)) :=
  threshold_table hp (marginals hp)

theorem graph_core_zero_criterion (hp : Valid p) :
    Tendsto (fun n => law false n (p n) Core) atTop (𝓝 0) ↔
    Tendsto (fun n => z p n - K n) atTop atBot ∧ Tendsto (w p) atTop atTop :=
  core_graph_zero_iff hp (marginals hp)

theorem graph_core_one_criterion (hp : Valid p) :
    Tendsto (fun n => law false n (p n) Core) atTop (𝓝 1) ↔
    Tendsto (upperG p) atTop atTop :=
  core_graph_one_iff hp (marginals hp)

theorem digraph_core_zero_criterion (hp : Valid p) :
    Tendsto (fun n => law true n (p n) Core) atTop (𝓝 0) ↔ Tendsto (x p) atTop atBot :=
  core_digraph_zero_iff hp (marginals hp)

theorem digraph_core_one_criterion (hp : Valid p) :
    Tendsto (fun n => law true n (p n) Core) atTop (𝓝 1) ↔
    Tendsto (x p) atTop atTop ∧ Tendsto (fun n => t p n + (t p n)⁻¹) atTop atTop :=
  core_digraph_one_iff hp (marginals hp)
end RT
