module

public import RandomThresholds.MarkedTV

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {E I : Type*} [DecidableEq E] {s M : Finset E} {δ α β : ℝ}

lemma event_decouple (hp : p ∈ Set.Icc (0:ℝ) 1) {U V X D : Finset E → Prop}
    (hm : M ⊆ s) (hx : Reads M X) (hv : Reads (s \ M) V)
    (he : prob s p X = δ) (a : prob s p D ≤ α) (b : prob s p (fun u => X u ∧ D u) ≤ β)
    (h : ∀ u, ¬D u → (U u ↔ V u)) :
    |prob s p (fun u => X u ∧ U u)-δ*prob s p U| ≤ β+δ*α := by
  have g := event_difference (s:=s) hp V U D (fun u e => (h u e).symm)
  have e := event_difference (s:=s) hp (fun u => X u ∧ U u) (fun u => X u ∧ V u)
    (fun u => X u ∧ D u) (by
      intro u r
      by_cases f : X u
      · rw [h u (fun k => r ⟨f,k⟩)]
      · simp [f])
  rw [prob_indep p hm sdiff_subset (disjoint_left.mpr fun _ v w => (mem_sdiff.mp w).2 v)
    hx hv,he] at e
  have hd := (prob_bounds _ _ hp X).1.trans_eq he
  have l := mul_le_mul_of_nonneg_left (g.trans a) hd
  rw [← abs_of_nonneg hd,← abs_mul,mul_sub,abs_of_nonneg hd] at l
  exact (abs_sub_le _ _ _).trans (add_le_add (e.trans b) l)

omit [DecidableEq E] in
lemma marked_reads {A B : I → Finset E → Prop} (S T : Finset I)
    (a : ∀ j, Reads M (A j)) (b : ∀ j, Reads M (B j)) (P : ℕ → ℕ → Prop) :
    Reads M (fun u => P (indicatorCount A S u) (indicatorCount B T u)) := by
  intro u v e
  have g : indicatorCount A S u = indicatorCount A S v := by
    unfold indicatorCount
    congr 1
    exact filter_congr fun j _ => a j u v e
  have h : indicatorCount B T u = indicatorCount B T v := by
    unfold indicatorCount
    congr 1
    exact filter_congr fun j _ => b j u v e
  dsimp only
  rw [g,h]

omit [DecidableEq E] in
lemma paired_change (hp : p ∈ Set.Icc (0:ℝ) 1) {X D D' : Finset E → Prop}
    (g : prob s p (fun u => X u ∧ D u) ≤ α)
    (h : prob s p (fun u => X u ∧ D' u) ≤ β) :
    prob s p (fun u => X u ∧ (D u ∨ D' u)) ≤ α+β := by
  apply le_trans _ ((prob_or_le _ hp _ _).trans (add_le_add g h))
  exact prob_mono _ _ hp fun _ _ a => and_or_left.mp a

end RT
