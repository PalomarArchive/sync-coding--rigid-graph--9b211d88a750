module

public import RandomThresholds.WitnessRate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {R : Network (Fin n)}

def SwapWitness (R : Network (Fin n)) :=
  ∃ x y : Fin n, x ≠ y ∧ Auto R (Equiv.swap x y)

lemma isolate_swap (a b : Fin n) (ha : Isolate R a) (hb : Isolate R b) :
    Auto R (Equiv.swap a b) := by
  apply inj_auto _ (Equiv.swap a b).injective
  intro u v e
  have ua : u ≠ a := fun eq => (ha v).1 (eq ▸ e)
  have ub : u ≠ b := fun eq => (hb v).1 (eq ▸ e)
  have va : v ≠ a := fun eq => (ha u).2 (eq ▸ e)
  have vb : v ≠ b := fun eq => (hb u).2 (eq ▸ e)
  rwa [Equiv.swap_apply_of_ne_of_ne ua ub,Equiv.swap_apply_of_ne_of_ne va vb]

lemma swap_of_many_isolates (g : ¬FewIsolates R) : SwapWitness R := by
  unfold FewIsolates at g
  push Not at g
  obtain ⟨x,y,a,b,c⟩ := g
  exact ⟨x,y,c,isolate_swap x y a b⟩

lemma swap_of_failed_test (loop : Loopless R) (h : ¬LocalAsym R) : SwapWitness R := by
  rcases not_and_or.mp h with g|g
  · exact swap_of_many_isolates g
  · obtain ⟨x,y,e,k⟩ := swap_of_many_isolates g
    exact ⟨x,y,e,by rw [← comp_invol loop];exact k.compGraph⟩

lemma swap_not_asym (h : SwapWitness R) : ¬Asym R := by
  obtain ⟨x,y,e,a⟩ := h
  intro g
  exact e (by simpa using (congrFun (g _ a) x).symm)

lemma swap_moved {a b : Fin n} (e : a ≠ b) :
    (moved (Equiv.swap a b)).card = 2 := by
  have h : moved (Equiv.swap a b) = {a,b} := by
    ext x
    rw [mem_moved]
    by_cases u : x = a
    · subst x; simp [e.symm]
    by_cases v : x = b
    · subst x; simp [e]
    rw [Equiv.swap_apply_of_ne_of_ne u v]
    simp [u,v]
  rw [h]
  simp [e]

lemma TestCertificate.swap (h : TestCertificate R) (loop : Loopless R) :
    ¬Asym R ↔ SwapWitness R :=
  ⟨fun g => swap_of_failed_test loop (mt h.1.1.1.mpr g),swap_not_asym⟩

lemma TestCertificate.single (h : TestCertificate R) :
    ¬Core R ↔ SingleRetraction R := by
  refine ⟨h.1.2,?_⟩
  rintro ⟨f,a,_⟩ g
  exact core_iff_no_retraction.mp g ⟨f,a⟩

lemma TestCertificate.nonrigid (h : TestCertificate R) (loop : Loopless R) :
    ¬Rigid R ↔ SwapWitness R ∨ SingleRetraction R := by
  rw [rigid_iff,← h.swap loop,← h.single,not_and_or]

lemma TestCertificate.tiny_map (h : TestCertificate R) (loop : Loopless R) :
    ¬Rigid R ↔ ∃ f, Pres R f ∧ (moved f).card ∈ Set.Icc 1 2 := by
  constructor
  · rw [h.nonrigid loop]
    rintro (⟨x,y,e,a⟩|⟨f,b,v⟩)
    · exact ⟨_,fun i j => (a.2 i j).mpr,by rw [swap_moved e];norm_num⟩
    · exact ⟨f,b.1,by rw [v];norm_num⟩
  · rintro ⟨f,hf,k⟩ g
    have e := moved_zero.mpr (g f hf)
    exact (show ¬1 ≤ (moved f).card by omega) k.1

end RT
