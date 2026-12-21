module

public import RandomThresholds.CostTable
public import RandomThresholds.CostDirected

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma LargeSize.rate_identity (h : LargeSize n) : symRate n = (n:ℝ)^(-(1/100:ℝ)) := by
  rw [Real.rpow_def_of_pos h.rate.hn,symRate,L]
  congr 1
  ring

/-- No loss in the power from summing the large blocks. -/
theorem endpoint_tables (hn : 1000000000000 ≤ L n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    PowerTableWithin n p (625*(n:ℝ)^(-(1/100:ℝ))) ∧
    SmoothTableWithin n p (625*(n:ℝ)^(-(1/100:ℝ))) ∧
    ∀ d, 1-1536*(n:ℝ)^(-(1/100:ℝ)) ≤ law d n p TestCertificate := by
  have h : LargeSize n := hn
  rw [← h.rate_identity]
  have o := h.endpoint
  have e := symRate_pos n
  exact ⟨o.table hp (by linarith only [e]),o.smooth_table hp (by linarith only [e]),
    fun d => le_trans (le_of_eq (by ring)) (o.certificate hp d)⟩

theorem uniform_endpoint_tables : ∀ᶠ n in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1,
    PowerTableWithin n p (625*(n:ℝ)^(-(1/100:ℝ))) ∧
    SmoothTableWithin n p (625*(n:ℝ)^(-(1/100:ℝ))) ∧
    ∀ d, 1-1536*(n:ℝ)^(-(1/100:ℝ)) ≤ law d n p TestCertificate := by
  filter_upwards [log_top.eventually (eventually_ge_atTop 1000000000000)] with n h p hp
  exact endpoint_tables h hp

end RT
