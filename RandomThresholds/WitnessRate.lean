module

public import RandomThresholds.DirectedTestRate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

def TestCertificate (R : Network (Fin n)) :=
  JointSuccess R ∧ (Core R ↔ NoFold R)

lemma certificate_of_tests {R : Network (Fin n)} (loop : Loopless R)
    (a : Asym R ↔ LocalAsym R) (b : ¬coreFault R) : TestCertificate R := by
  have c : Core R ↔ LocalCore R := by_contra fun g => b (Or.inl g)
  have f : Core R ↔ NoFold R :=
    ⟨core_noFold loop,fun g => by_contra fun t => b (Or.inr ⟨g,t⟩)⟩
  exact ⟨⟨⟨a,c,by rw [rigid_iff,a,c,and_comm,LocalRigid]⟩,
    fun g => single_of_not_noFold loop (mt f.mpr g)⟩,f⟩

theorem TestOrder.certificate_faults (o : TestOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (d : Bool) : law d n p (fun R => ¬TestCertificate R) ≤ 256*powerCost n := by
  have c := Set.Ioo_subset_Icc_self hp
  apply le_trans _ (((prob_or_le _ c _ _).trans
    (add_le_add (o.test_asym d hp) (o.core_fault hp d))).trans (le_of_eq (by ring)))
  apply prob_mono _ _ c
  intro u _ e
  exact or_iff_not_imp_left.mpr fun a =>
    by_contra fun b => e (certificate_of_tests net_loop (not_not.mp a) b)

theorem TestOrder.certificate (o : TestOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (d : Bool) : 1-256*powerCost n ≤ law d n p TestCertificate := by
  have g := o.certificate_faults hp d
  unfold law at *
  rw [prob_not] at g
  linarith only [g]

lemma powerCost_eventually {c ε : ℝ} (hc : c < 1/100) (he : 0 < ε) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*powerCost n < ε/(n:ℝ)^c := by
  have g := (powerCost_polynomial hc).const_mul C
  rw [mul_zero] at g
  filter_upwards [rate_order_eventual,g.eventually (gt_mem_nhds he)] with n o e
  rw [Real.rpow_def_of_pos o.hn,mul_comm (log _),lt_div_iff₀ (exp_pos _)]
  change C*powerCost n*exp (c*L n) < ε
  linarith only [e]

theorem uniform_certificate {c ε : ℝ} (hc : c < 1/100) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1, ∀ d : Bool,
      1-ε/(n:ℝ)^c < law d n p TestCertificate := by
  filter_upwards [test_order_eventual,powerCost_eventually hc he 256] with n o e
  exact fun _ hp d => lt_of_lt_of_le (sub_lt_sub_left e _) (o.certificate hp d)

theorem uniform_tests_power {c ε : ℝ} (hc : c < 1/100) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1, ∀ d : Bool,
      1-ε/(n:ℝ)^c < law d n p JointSuccess := by
  filter_upwards [uniform_certificate hc he] with n h
  intro p hp d
  exact (h p hp d).trans_le (prob_mono _ _ (Set.Ioo_subset_Icc_self hp) fun _ _ g => g.1)

end RT
