module

public import RandomThresholds.Covariance
public import RandomThresholds.DecimalBounds
public import RandomThresholds.DenseWindow

@[expose] public section
noncomputable section
namespace RT
open Real Filter Topology
open scoped Classical

variable {p : ℕ → ℝ}

/-- The zero and one criteria, including oscillating parameters. -/
structure ManuscriptCriteria (p : ℕ → ℝ) : Prop where
  graph_asym : Threshold (fun n => law false n (p n) Asym) (fun n => z p n - L n)
  digraph_asym : Threshold (fun n => law true n (p n) Asym) (fun n => 2*z p n - L n)
  graph_rigid : Threshold (fun n => law false n (p n) Rigid) (fun n => z p n - K n)
  digraph_rigid : Threshold (fun n => law true n (p n) Rigid) (fun n => min (x p n) (y p n))
  graph_one : Tendsto (fun n => law false n (p n) Core) atTop (𝓝 1) ↔
    Tendsto (fun n => max (z p n-K n) (-log (w p n))) atTop atTop
  graph_zero : Tendsto (fun n => law false n (p n) Core) atTop (𝓝 0) ↔
    Tendsto (fun n => z p n-K n) atTop atBot ∧ Tendsto (w p) atTop atTop
  digraph_one : Tendsto (fun n => law true n (p n) Core) atTop (𝓝 1) ↔
    Tendsto (x p) atTop atTop ∧ Tendsto (fun n => t p n + (t p n)⁻¹) atTop atTop
  digraph_zero : Tendsto (fun n => law true n (p n) Core) atTop (𝓝 0) ↔
    Tendsto (x p) atTop atBot

theorem manuscript_criteria (hp : Valid p) : ManuscriptCriteria p := by
  obtain ⟨a,b,c,d⟩ := thresholds hp
  exact ⟨a,b,c,d,graph_core_one_criterion hp,graph_core_zero_criterion hp,
    digraph_core_one_criterion hp,digraph_core_zero_criterion hp⟩

/-- All three possibilities for a sparse core transition. -/
structure SparseTransition (f u : ℕ → ℝ) : Prop where
  ends : Threshold f u
  window : ∀ c : ℝ, Tendsto u atTop (𝓝 c) → Tendsto f atTop (𝓝 (F c))

lemma sparse_transition {f u : ℕ → ℝ} (h : Approx f (fun n => F (u n))) :
    SparseTransition f u := ⟨curveF.threshold h,fun _ v => curveF.window h v⟩

end RT
