module

public import RandomThresholds.ManuscriptCriteria

@[expose] public section
noncomputable section
namespace RT
open Real Filter Topology
open scoped Classical

variable {p : ℕ → ℝ}

/-- Critical windows used in Tables 1–3 of Theorem 1.2. -/
structure ManuscriptWindows (p : ℕ → ℝ) : Prop where
  asymG : ∀ c, Tendsto (fun n => z p n-L n) atTop (𝓝 c) →
    Tendsto (fun n => law false n (p n) Asym) atTop (𝓝 (A c))
  asymD : ∀ c, Tendsto (fun n => 2*z p n-L n) atTop (𝓝 c) →
    Tendsto (fun n => law true n (p n) Asym) atTop (𝓝 (A c))
  rigidG : ∀ c, Tendsto (fun n => z p n-K n) atTop (𝓝 c) →
    Tendsto (fun n => law false n (p n) Rigid) atTop (𝓝 (F c))
  rigidSparseD : ∀ c, Tendsto (x p) atTop (𝓝 c) →
    Tendsto (fun n => law true n (p n) Rigid) atTop (𝓝 (F c))
  rigidDenseD : ∀ c, Tendsto (y p) atTop (𝓝 c) →
    Tendsto (fun n => law true n (p n) Rigid) atTop (𝓝 (A c))
  sparseG : (∀ᶠ n in atTop, p n ≤ 1/2) →
    SparseTransition (fun n => law false n (p n) Core) (fun n => n*p n-K n)
  sparseD : (∀ᶠ n in atTop, p n ≤ 1/2) →
    SparseTransition (fun n => law true n (p n) Core) (x p)
  denseGAbove : (∀ᶠ n in atTop, 1/2 ≤ p n) → Tendsto (fun n => t p n-K n) atTop atTop →
    Tendsto (fun n => law false n (p n) Core) atTop (𝓝 1)
  denseGWindow : (∀ᶠ n in atTop, 1/2 ≤ p n) → ∀ c, Tendsto (fun n => t p n-K n) atTop (𝓝 c) →
    Tendsto (fun n => law false n (p n) Core) atTop (𝓝 (F c))
  denseGZero : (∀ᶠ n in atTop, 1/2 ≤ p n) → Tendsto (fun n => t p n-K n) atTop atBot →
    Tendsto (w p) atTop atTop → Tendsto (fun n => law false n (p n) Core) atTop (𝓝 0)
  completeWindow : ∀ a, Tendsto (w p) atTop (𝓝 a) →
    Tendsto (fun n => law false n (p n) Core) atTop (𝓝 (exp (-a/2)))
  denseDLarge : (∀ᶠ n in atTop, 1/2 ≤ p n) → Tendsto (t p) atTop atTop →
    Tendsto (fun n => law true n (p n) Core) atTop (𝓝 1)
  denseDFinite : ∀ c, Tendsto (t p) atTop (𝓝 c) →
    Tendsto (fun n => law true n (p n) Core) atTop (𝓝 (Dcore c))
  denseDZero : Tendsto (t p) atTop (𝓝 0) →
    Tendsto (fun n => law true n (p n) Core) atTop (𝓝 1)

theorem manuscript_windows (hp : Valid p) : ManuscriptWindows p := by
  have h := marginals hp
  exact ⟨fun _ e => curveA.window h.ga e,fun _ e => curveA.window h.da e,
    fun _ => rigid_graph_window hp h,fun _ => rigid_digraph_sparse hp h,
    fun _ => rigid_digraph_dense hp h,fun e => sparse_transition (core_graph_sparse hp h e),
    fun e => sparse_transition (core_digraph_sparse h e),core_graph_dense_one hp h,
    fun e _ => core_graph_dense_finite hp h e,core_graph_dense_zero hp h,
    fun _ => dense_graph_window hp,core_digraph_large h,fun _ => dense_core_limit hp,
    fun e => by simpa [Dcore,mu] using dense_core_limit hp e⟩

end RT
