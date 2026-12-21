module

public import RandomThresholds.SmallSupport

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma TestOrder.law_certificate (o : TestOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (d : Bool) (P Q : Network (Fin n) → Prop)
    (h : ∀ R, Loopless R → TestCertificate R → (P R ↔ Q R)) :
    |law d n p P - law d n p Q| ≤ 256*powerCost n := by
  have g := o.certificate_faults hp d
  have c := Set.Ioo_subset_Icc_self hp
  rw [abs_sub_le_iff]
  constructor
  · apply (prob_cost _ c _ _).trans
    apply le_trans _ g
    exact prob_mono _ _ c fun _ _ a e => a.2 ((h _ net_loop e).mp a.1)
  · apply (prob_cost _ c _ _).trans
    apply le_trans _ g
    exact prob_mono _ _ c fun _ _ a e => a.2 ((h _ net_loop e).mpr a.1)

lemma symmetric_core_exact (d : Bool) (n : ℕ) (p : ℝ) :
    law d n p (fun R => Core R ∧ ¬Asym R) = law d n p Core - law d n p Rigid := by
  unfold law prob avg
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  by_cases c : Core (net d u) <;> by_cases a : Asym (net d u) <;> simp [rigid_iff,c,a,ind]

theorem TestOrder.min_one_prob (o : TestOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) (d : Bool) :
    |law d n p (MinSupport 1) - (1-law d n p Core)| ≤ 256*powerCost n := by
  have g := o.law_certificate hp d (MinSupport 1) (fun R => ¬Core R)
    (fun _ _ h => h.min_one)
  simpa only [law,prob_not] using g

theorem TestOrder.min_two_prob (o : TestOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) (d : Bool) :
    |law d n p (MinSupport 2) - (law d n p Core-law d n p Rigid)| ≤ 256*powerCost n := by
  rw [← symmetric_core_exact]
  exact o.law_certificate hp d _ _ (fun _ loop h => h.min_two loop)

theorem TestOrder.min_two_graph (o : TestOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law false n p (MinSupport 2) - (p^(n.choose 2)+covApprox n (n*(1-p)) 0)| ≤
      445*powerCost n := by
  have a := abs_le.mp (o.min_two_prob hp false)
  have b := abs_le.mp (o.graph_transition hp)
  have g := abs_le.mp (o.omitted_dist hp)
  unfold omittedBias at g
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,g.1,g.2]

theorem TestOrder.min_two_digraph (o : TestOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law true n p (MinSupport 2) - (Dcore (n*(1-p))-A (2*(n*(1-p))-L n))| ≤
      300*powerCost n := by
  have a := abs_le.mp (o.min_two_prob hp true)
  rw [abs_le]
  rcases le_total p (1/2) with h|h
  · have b := o.rigid_sparse_gap true hp h
    have g := o.dense_factors h
    have s := (law_bounds true n (Set.Ioo_subset_Icc_self hp)).snd
    have e := (dc_unit (mul_pos o.hn (flip_open hp).1).le).2
    have f := (A_unit (2*(n*(1-p))-L n)).2
    constructor <;> linarith only [a.1,a.2,b,g.1,g.2,s,e,f,power_sym n,power_pos n]
  · have g := abs_le.mp (o.dense_rigid_cost hp h)
    have b := abs_le.mp ((o.dense p ⟨h,hp.2.le⟩).trans o.power_order)
    constructor <;> linarith only [a.1,a.2,b.1,b.2,g.1,g.2]

end RT
