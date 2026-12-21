module

public import RandomThresholds.DegreeAgreement

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℕ → ℝ}

lemma asym_local {R : Network (Fin n)} (loop : Loopless R) (h : Asym R) :
    LocalAsym R := ⟨asym_few h,asym_few ((asym_comp loop).mpr h)⟩

theorem asym_test_error (d : Bool) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    law d n r (fun R => ¬ (Asym R ↔ LocalAsym R)) ≤
      law d n (min r (1-r)) ResidualSym := by
  rcases le_total r (1-r) with h|h
  · rw [min_eq_left h]
    apply prob_mono _ _ hr
    intro u _ e
    have g := mt (fun k => iff_of_true k (asym_local net_loop k)) e
    exact ⟨(by_contra fun f => e (iff_of_false g f) : LocalAsym (net d u)).1,g⟩
  · rw [min_eq_right h,← law_comp]
    apply prob_mono _ _ hr
    intro u _ e
    have g := mt (fun k => iff_of_true k (asym_local net_loop k)) e
    exact ⟨(by_contra fun f => e (iff_of_false g f) : LocalAsym (net d u)).2,
      mt (asym_comp net_loop).mp g⟩

theorem local_asym_test (d : Bool) (hp : Valid p) :
    Tendsto (fun n => law d n (p n) (fun R => Asym R ↔ LocalAsym R)) atTop (𝓝 1) := by
  apply law_whp_of_failure
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((asym_iff_residual d hp).mp (asym_formula d hp))
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1)
    (Eventually.of_forall fun n => asym_test_error d (hp.closed n))

def LocalAgreement (R : Network (Fin n)) :=
  (Asym R ↔ LocalAsym R) ∧ (Core R ↔ LocalCore R) ∧ (Rigid R ↔ LocalRigid R)

/-- One joint event for all three tests. None of the predicates use p. -/
theorem simultaneous_tests (d : Bool) (hp : Valid p) :
    Tendsto (fun n => law d n (p n) LocalAgreement) atTop (𝓝 1) := by
  apply law_whp_mono hp (law_whp_and hp (local_asym_test d hp) (local_core_test d hp))
  intro n R _ h
  exact ⟨h.1,h.2,by rw [rigid_iff,h.1,h.2,and_comm,LocalRigid]⟩

theorem local_rigidity_test (d : Bool) (hp : Valid p) :
    Tendsto (fun n => law d n (p n) (fun R => Rigid R ↔ LocalRigid R)) atTop (𝓝 1) :=
  law_whp_mono hp (simultaneous_tests d hp) fun _ _ _ h => h.2.2

/-- A single exceptional probability covers a failed test or a missing one-move witness. -/
theorem simultaneous_witness (d : Bool) (hp : Valid p) :
    Tendsto (fun n => law d n (p n)
      (fun R => LocalAgreement R ∧ (¬Core R → SingleRetraction R))) atTop (𝓝 1) :=
  law_whp_and hp (simultaneous_tests d hp) (one_vertex_retraction d hp)
end RT
