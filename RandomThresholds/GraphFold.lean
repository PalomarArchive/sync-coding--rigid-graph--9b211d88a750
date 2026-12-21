module

public import RandomThresholds.StrandedFold

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

def leafException {n : ℕ} (u : Finset (Edge n)) :=
  NoFold (net false u) ∧ ¬ twoPlus false u

def FoldGap (d : Bool) {n : ℕ} (u : Finset (Edge n)) :=
  NoFold (net d u) ∧ ¬Core (net d u)

variable {p : ℕ → ℝ}

lemma exception_thin (hp : Valid p) (h : ∀ᶠ n in atTop, p n ≤ thinCut n) :
    Tendsto (fun n => prob (edges false n) (p n) leafException) atTop (𝓝 0) := by
  have g : Tendsto (shift false p) atTop atBot := by
    apply tendsto_atBot_mono' _ _
      (tendsto_neg_atTop_atBot.comp (log_top.atTop_div_const (by norm_num : (0:ℝ)<5)))
    filter_upwards [h,thin_eventually] with n hn e
    norm_num [shift,b,Function.comp_apply]
    linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) n),e.1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (isolates_diverge false hp g 0)
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  apply prob_mono _ _ (hp.closed n)
  intro u _ a
  change NumIsolates (net false u) ≤ 0
  rw [Nat.le_zero,NumIsolates,card_eq_zero,eq_empty_iff_forall_notMem]
  exact fun i hi => noFold_iso hn a.1 i (mem_filter.mp hi).2

lemma exception_band (hp : Valid p) (h : ∀ᶠ n in atTop, Band n (p n)) :
    Tendsto (fun n => prob (edges false n) (p n) leafException) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (local_failure_zero hp h)
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact prob_mono _ _ (hp.closed n) fun _ _ e a => e.2 (noFold_local hn e.1 a)

lemma exception_high (hp : Valid p) (h : ∀ᶠ n in atTop, bulkCut n ≤ p n) :
    Tendsto (fun n => prob (edges false n) (p n) leafException) atTop (𝓝 0) := by
  have g : Tendsto (leafShift false p) atTop atTop := by
    apply tendsto_atTop_mono' _ _ bulk_above
    filter_upwards [h,bulk_eventually] with n hn e
    simp only [leafShift,sizeMean,b,Bool.false_eq_true,ite_false,Nat.cast_one,one_mul,← e.2]
    exact sub_le_sub (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)) le_rfl
  have a := (tendsto_const_nhds (x := (1:ℝ))).sub (twoPlus_above hp g)
  rw [sub_self] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  apply Eventually.of_forall
  intro n
  rw [← prob_not]
  exact prob_mono _ _ (hp.closed n) fun _ _ e => e.2

theorem graph_exception_zero (hp : Valid p) :
    Tendsto (fun n => prob (edges false n) (p n) leafException) atTop (𝓝 0) := by
  apply clip_limit p bulkCut (fun n r => prob (edges false n) r leafException)
  · apply clip_limit (p ⊓ bulkCut) thinCut (fun n r => prob (edges false n) r leafException)
    · exact exception_thin ((hp.min bulk_valid).min thin_valid)
        (Eventually.of_forall fun _ => min_le_right _ _)
    · apply exception_band ((hp.min bulk_valid).max thin_valid)
      filter_upwards [thin_eventually,bulk_eventually] with n e a
      rw [Band,← e.1,← a.2]
      exact ⟨mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _),
        mul_le_mul_of_nonneg_left (max_le (min_le_right _ _) e.2) (Nat.cast_nonneg _)⟩
  · exact exception_high (hp.max bulk_valid) (Eventually.of_forall fun _ => le_max_right _ _)

theorem graph_fold_gap (hp : Valid p) :
    Tendsto (fun n => prob (edges false n) (p n) (FoldGap false)) atTop (𝓝 0) := by
  have e := (graph_exception_zero hp).add ((graph_core_iff_residual hp).mp (graph_core hp))
  rw [add_zero] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  apply Eventually.of_forall
  intro n
  apply le_trans _ (prob_or_le _ (hp.closed n) _ _)
  apply prob_mono _ _ (hp.closed n)
  intro u _ g
  by_cases a : twoPlus false u
  · exact Or.inr ⟨⟨a,noFold_complement g.1⟩,g.2⟩
  · exact Or.inl ⟨g.1,a⟩
end RT
