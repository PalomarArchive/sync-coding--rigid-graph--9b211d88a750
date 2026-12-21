module

public import RandomThresholds.SwapWitness

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {R : Network (Fin n)}

/-- Minimum number moved by a nonidentity endomorphism, with a separate rigid case. -/
def MinSupport (k : ℕ) (R : Network (Fin n)) :=
  (∃ f, Pres R f ∧ f ≠ id ∧ (moved f).card = k) ∧
    ∀ f, Pres R f → f ≠ id → k ≤ (moved f).card

lemma one_moved_collision {f : Fin n → Fin n} (h : (moved f).card = 1) :
    ¬Function.Injective f := by
  obtain ⟨x,hx⟩ := card_eq_one.mp h
  have ne : f x ≠ x := mem_moved.mp (by rw [hx];simp)
  have v : f x ∉ moved f := by rw [hx,mem_singleton];exact ne
  rw [mem_moved,not_not] at v
  exact fun hf => ne (hf v)

lemma minSupport_unique {j k : ℕ} (h : MinSupport j R) (g : MinSupport k R) : j = k := by
  obtain ⟨f,hf,ne,a⟩ := h.1
  obtain ⟨v,hv,nv,b⟩ := g.1
  exact le_antisymm ((h.2 v hv nv).trans_eq b) ((g.2 f hf ne).trans_eq a)

lemma minSupport_not_rigid {k : ℕ} (h : MinSupport k R) : ¬Rigid R := by
  obtain ⟨f,hf,ne,_⟩ := h.1
  exact fun e => ne (e f hf)

theorem TestCertificate.min_one (h : TestCertificate R) :
    MinSupport 1 R ↔ ¬Core R := by
  constructor
  · rintro ⟨⟨f,a,_,b⟩,_⟩ g
    exact one_moved_collision b (g _ a)
  · intro g
    obtain ⟨f,a,b⟩ := h.single.mp g
    refine ⟨⟨f,a.1,a.2.2,b⟩,fun v _ ne => ?_⟩
    have := mt moved_zero.mp ne
    omega

theorem TestCertificate.min_two (h : TestCertificate R) (loop : Loopless R) :
    MinSupport 2 R ↔ Core R ∧ ¬Asym R := by
  constructor
  · intro g
    have c : Core R := by_contra fun k => (by decide : (2:ℕ) ≠ 1)
      (minSupport_unique g (h.min_one.mpr k))
    exact ⟨c,fun e => minSupport_not_rigid g (rigid_iff.mpr ⟨e,c⟩)⟩
  · rintro ⟨c,g⟩
    obtain ⟨x,y,ne,a⟩ := (h.swap loop).mp g
    have v : (Equiv.swap x y : Fin n → Fin n) ≠ id := by
      exact mt moved_zero.mpr (by rw [swap_moved ne];decide)
    refine ⟨⟨_,fun i j => (a.2 i j).mpr,v,swap_moved ne⟩,fun f hf e => ?_⟩
    have b := mt moved_zero.mp e
    have l : (moved f).card ≠ 1 := fun j => one_moved_collision j (c f hf)
    omega

def SupportCertificate (R : Network (Fin n)) :=
  TestCertificate R ∧ (¬Asym R ↔ SwapWitness R) ∧
    (MinSupport 1 R ↔ ¬Core R) ∧ (MinSupport 2 R ↔ Core R ∧ ¬Asym R) ∧
    (¬Rigid R ↔ MinSupport 1 R ∨ MinSupport 2 R)

lemma TestCertificate.support (h : TestCertificate R) (loop : Loopless R) :
    SupportCertificate R := by
  refine ⟨h,h.swap loop,h.min_one,h.min_two loop,?_⟩
  rw [rigid_iff,h.min_one,h.min_two loop]
  tauto

theorem uniform_small_support {c ε : ℝ} (hc : c < 1/100) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1, ∀ d : Bool,
      1-ε/(n:ℝ)^c < law d n p SupportCertificate := by
  filter_upwards [uniform_certificate hc he] with n h
  intro p hp d
  exact (h p hp d).trans_le (prob_mono _ _ (Set.Ioo_subset_Icc_self hp)
    fun _ _ g => g.support net_loop)

end RT
