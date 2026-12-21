module

public import RandomThresholds.ExplicitBand

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

theorem LargeSize.tests (h : LargeSize n) : TestOrder n := by
  refine ⟨⟨⟨h.rate,?_,fun _ hp => h.rate.central_bound hp,h.dense_rate⟩,h.band⟩,
    by linarith [h.half],h.dense_agreement⟩
  intro p hp hb
  obtain ⟨a,b⟩ := h.band p hp hb
  exact ⟨a.trans h.band_cost,b.trans h.band_cost⟩

theorem effective_tables (hn : 1000000000000 ≤ L n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    TableWithin n p (107*slowRate n) ∧ RefinedTableWithin n p (107*(1/L n)) ∧
    PowerTableWithin n p (numericalRate n) ∧ SmoothTableWithin n p (numericalRate n) ∧
    ∀ d, 1-numericalRate n ≤ law d n p TestCertificate := by
  have h : LargeSize n := hn
  have o := h.tests
  have a := h.numerical
  have b := power_pos n
  exact ⟨o.table_rate hp,o.table_rate₂ hp,o.table hp (by linarith only [a,b]),
    o.smooth_table hp (by linarith only [a,b]),
    fun d => le_trans (by linarith only [a,b]) (o.certificate hp d)⟩

lemma LargeSize.numerical_eq (h : LargeSize n) :
    numericalRate n = (n:ℝ) ^ (-(9999/1000000:ℝ)) := by
  rw [Real.rpow_def_of_pos h.rate.hn,numericalRate,mul_comm,L]

theorem effective_polynomial (hn : 1000000000000 ≤ L n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    SmoothTableWithin n p (54000*(L n^16*symRate n)) ∧
    ∀ d, 1-54000*(L n^16*symRate n) ≤ law d n p TestCertificate := by
  have h : LargeSize n := hn
  have a := h.budget
  have b := power_pos n
  exact ⟨h.tests.smooth_table hp (by linarith only [a,b]),
    fun d => le_trans (by linarith only [a,b]) (h.tests.certificate hp d)⟩

end RT
