module

public import RandomThresholds.DenseTransfer
public import RandomThresholds.Asymmetry

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {p q : ℕ → ℝ}

lemma directed_clip (h : DirectedCoreLaw (p ⊓ q)) (g : DirectedCoreLaw (p ⊔ q)) :
    DirectedCoreLaw p :=
  clip_limit p q (fun n r => law true n r Core - F (2*n*r-K n)*Dcore (n*(1-r))) h g

def denseCut (n : ℕ) := 1-bulkCut n

lemma denseCut_valid : Valid denseCut := bulk_valid.flip

def halfRate (_ : ℕ) : ℝ := 1/2
lemma half_valid : Valid halfRate := by intro n; norm_num [halfRate]

theorem directed_right (hp : Valid p) (h : ∀ᶠ n in atTop, 1/2 ≤ p n)
    (hg : GraphCoreLaw (mutualRate (p ⊓ denseCut))) : DirectedCoreLaw p := by
  apply directed_clip (q := denseCut)
  · apply directed_middle (hp.min denseCut_valid) _ _ hg
    · filter_upwards [h,bulk_eventually] with n hn e
      exact le_min hn (by unfold denseCut; linarith only [e.1])
    · filter_upwards [bulk_eventually] with n e
      rw [t,← e.2]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have a : (p ⊓ denseCut) n ≤ 1-bulkCut n := min_le_right (p n) (denseCut n)
      linarith
  · apply directed_high (hp.max denseCut_valid)
    · filter_upwards [h] with n hn
      exact hn.trans (le_max_left _ _)
    · filter_upwards [bulk_eventually] with n e
      rw [t,← e.2]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have a : 1-bulkCut n ≤ (p ⊔ denseCut) n := le_max_right (p n) (denseCut n)
      linarith

theorem directed_of_two_graphs (hp : Valid p)
    (hu : GraphCoreLaw (underRate (p ⊓ halfRate)))
    (hm : GraphCoreLaw (mutualRate ((p ⊔ halfRate) ⊓ denseCut))) : DirectedCoreLaw p :=
  directed_clip (q := halfRate)
    (directed_left (hp.min half_valid) (Eventually.of_forall fun n => min_le_right (p n) (halfRate n)) hu)
    (directed_right (hp.max half_valid) (Eventually.of_forall fun n => le_max_right (p n) (halfRate n)) hm)

theorem directed_of_graph (hg : ∀ q, Valid q → GraphCoreLaw q) (hp : Valid p) :
    DirectedCoreLaw p :=
  directed_of_two_graphs hp (hg _ (hp.min half_valid).underRate)
    (hg _ ((hp.max half_valid).min denseCut_valid).mutualRate)

theorem main_iff_graph : MainTheorem ↔ ∀ p, Valid p → GraphCoreLaw p := by
  rw [main_iff_cores]
  exact ⟨fun h p hp => (h p hp).graph,fun h p hp => ⟨h p hp,directed_of_graph h hp⟩⟩

theorem main_iff_graph_residual : MainTheorem ↔ ∀ p, Valid p →
    Tendsto (fun n => prob (edges false n) (p n) GraphResidual) atTop (𝓝 0) := by
  rw [main_iff_graph]
  exact ⟨fun h p hp => (graph_core_iff_residual hp).mp (h p hp),
    fun h p hp => (graph_core_iff_residual hp).mpr (h p hp)⟩
end RT
