module

public import RandomThresholds.RigidRate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

/-- A common absolute error for all six table entries. -/
theorem TableOrder.table_rate (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    TableWithin n p (107*slowRate n) := by
  have s := o.slow_pos
  have g := asym_uniform_error false o.size o.large hp
  have d := asym_uniform_error true o.size o.large hp
  simp [b,mul_assoc] at g d
  exact ⟨g.trans_lt (by linarith [o.sym_le]),d.trans_lt (by linarith [o.sym_le]),
    (o.graph_rate hp).trans_lt (by linarith),(o.directed_rate hp).trans_lt (by linarith),
    (o.rigid_G hp).trans_lt (by linarith),(o.rigid_D hp).trans_lt (by linarith)⟩

theorem uniform_table_rate : ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1,
    TableWithin n p (107*(log (log n)/log n)) :=
  table_order_eventual.mono fun _ h _ hp => h.table_rate hp

end RT
