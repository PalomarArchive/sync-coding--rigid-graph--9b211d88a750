module

public import RandomThresholds.MarkedCoupling

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {i j : Fin n}

lemma star_change_mixed (d : Bool) (hp : p ∈ Set.Icc (0:ℝ) 1) (ne : i ≠ j)
    {P : ℕ → Prop} (hP : ∀ a, P a → a ≤ 1) :
    prob (edges d n) p (fun u => degreeFlag d (· = 0) i u ∧
      ¬(degreeFlag d P j u ↔ reducedFlag d P i j u)) ≤ b d*p * (extMass d 1 n p)^2 := by
  have ht : star d i ∩ star d j ⊆ edges d n := inter_subset_left.trans (star_sub _ _)
  have hm : star d i \ star d j ⊆ edges d n := sdiff_subset.trans (star_sub _ _)
  have hn : star d j \ star d i ⊆ edges d n := sdiff_subset.trans (star_sub _ _)
  have a := reads_card (star d i \ star d j) (fun a => a ≤ 1)
  have b := reads_card (star d j \ star d i) (fun a => a ≤ 1)
  have g := prob_indep p ht (union_subset hm hn) (by simp [disjoint_left]; grind)
    (reads_card _ (fun a => 1 ≤ a)) (reads_and a b)
  rw [prob_indep p hm hn (by simp [disjoint_left]; grind) a b,
    external_mass d ne p le_rfl,external_mass d ne.symm p le_rfl,← sq] at g
  apply le_trans _ (g.trans_le (mul_le_mul_of_nonneg_right (shared_mass d ne hp) (sq_nonneg _)))
  apply prob_mono _ _ hp
  intro u _ h
  obtain ⟨l,r⟩ := star_witness hP h.2
  refine ⟨l,?_,r⟩
  have c : (u ∩ star d i).card ≤ 1 := (show (u ∩ star d i).card = 0 from h.1).le.trans (by decide)
  rw [hit_split u (star d i) (star d j)] at c
  exact le_trans (Nat.le_add_left _ _) c

def starChanged (d : Bool) (P : ℕ → Prop) (i : Fin n) (S : Finset (Fin n))
    (u : Finset (Edge n)) :=
  indicatorCount (degreeFlag d P) S u ≠ indicatorCount (reducedFlag d P i) S u

lemma star_changed_cost (d : Bool) (hp : p ∈ Set.Icc (0:ℝ) 1)
    {P : ℕ → Prop} (hP : ∀ a, P a → a ≤ 1) {S : Finset (Fin n)} (hi : i ∉ S) :
    prob (edges d n) p (starChanged d P i S) ≤ n*(b d*p*extMass d 1 n p) ∧
    prob (edges d n) p (fun u => degreeFlag d (· = 0) i u ∧ starChanged d P i S u)
      ≤ n*(b d*p*(extMass d 1 n p)^2) := by
  have a : 0 ≤ extMass d 1 n p := cutoff_nonneg hp _ _
  have := hp.1
  have e (j : Fin n) (hj : j ∈ S) : i ≠ j := fun eq => hi (eq ▸ hj)
  have v := indicator_change_bound (A:=degreeFlag d P) (B:=reducedFlag d P i)
    (s:=edges d n) hp S (fun _ => True) (α:=b d*p*extMass d 1 n p)
    (by positivity) (fun j hj => by simp only [true_and];exact star_change d hp (e j hj) le_rfl hP)
  have w := indicator_change_bound (A:=degreeFlag d P) (B:=reducedFlag d P i)
    (s:=edges d n) hp S (degreeFlag d (· = 0) i) (α:=b d*p*(extMass d 1 n p)^2)
    (by positivity) (fun j hj => star_change_mixed d hp (e j hj) hP)
  simp only [true_and,Fintype.card_fin] at v w
  exact ⟨v,w⟩

lemma leaf_count_erase (d : Bool) (i : Fin n) (u : Finset (Edge n))
    (hi : ¬degreeFlag d (· = 1) i u) :
    J d u = indicatorCount (degreeFlag d (· = 1)) (univ.erase i) u := by
  rw [J,leaves,indicatorCount]
  apply congrArg Finset.card
  apply Finset.ext
  intro j
  rw [mem_filter,mem_filter,mem_erase]
  exact ⟨fun e => ⟨⟨fun eq => hi (eq ▸ e.2),e.1⟩,e.2⟩,fun e => ⟨e.1.2,e.2⟩⟩

end RT
