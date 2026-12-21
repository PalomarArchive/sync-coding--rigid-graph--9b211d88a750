module

public import RandomThresholds.StarCoupling

@[expose] public section
noncomputable section
namespace RT
open Real Finset
open scoped Classical

variable {n : ℕ} {p δ : ℝ} {i j : Fin n} {k : ℕ} {P : ℕ → Prop}

lemma star_change (d : Bool) (hp : p ∈ Set.Icc (0:ℝ) 1) (ne : i ≠ j)
    (hk : k ≤ 1) (hP : ∀ a, P a → a ≤ k) :
    prob (edges d n) p (fun u => ¬(degreeFlag d P j u ↔ reducedFlag d P i j u)) ≤
      b d*p * extMass d k n p := by
  have ht : star d i ∩ star d j ⊆ edges d n := inter_subset_left.trans (star_sub _ _)
  have hn : star d j \ star d i ⊆ edges d n := sdiff_subset.trans (star_sub _ _)
  have g := prob_indep p ht hn (by simp [disjoint_left]; grind)
    (reads_card _ (fun a => 1 ≤ a)) (reads_card _ (fun a => a ≤ k))
  rw [external_mass d ne p hk] at g
  apply le_trans (prob_mono _ _ hp fun _ _ h => star_witness hP h)
  rw [g]
  exact mul_le_mul_of_nonneg_right (shared_mass d ne hp) (cutoff_nonneg hp _ _)

lemma star_change_joint (d : Bool) (hp : p ∈ Set.Icc (0:ℝ) 1) (ne : i ≠ j)
    (hk : k ≤ 1) (hP : ∀ a, P a → a ≤ k) :
    prob (edges d n) p (fun u => degreeFlag d P i u ∧
      ¬(degreeFlag d P j u ↔ reducedFlag d P i j u)) ≤ b d*p * (extMass d k n p)^2 := by
  have ht : star d i ∩ star d j ⊆ edges d n := inter_subset_left.trans (star_sub _ _)
  have hm : star d i \ star d j ⊆ edges d n := sdiff_subset.trans (star_sub _ _)
  have hn : star d j \ star d i ⊆ edges d n := sdiff_subset.trans (star_sub _ _)
  have a := reads_card (star d i \ star d j) (fun a => a ≤ k)
  have b := reads_card (star d j \ star d i) (fun a => a ≤ k)
  have g := prob_indep p ht (union_subset hm hn) (by simp [disjoint_left]; grind)
    (reads_card _ (fun a => 1 ≤ a)) (reads_and a b)
  rw [prob_indep p hm hn (by simp [disjoint_left]; grind) a b,
    external_mass d ne p hk,external_mass d ne.symm p hk,← sq] at g
  apply le_trans _ (g.trans_le (mul_le_mul_of_nonneg_right (shared_mass d ne hp) (sq_nonneg _)))
  apply prob_mono _ _ hp
  intro u _ h
  obtain ⟨l,r⟩ := star_witness hP h.2
  refine ⟨l,?_,r⟩
  have c : (u ∩ star d i).card ≤ k := hP _ h.1
  rw [hit_split u (star d i) (star d j)] at c
  exact le_trans (Nat.le_add_left _ _) c

def starError (d : Bool) (k n : ℕ) (p δ : ℝ) :=
  (n:ℝ) * (2*(n*(b d*p*(extMass d k n p)^2 + δ*(b d*p*extMass d k n p))) + 2*δ^2)

theorem star_tv (d : Bool) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hk : k ≤ 1) (hP : ∀ a, P a → a ≤ k)
    (hδ : δ ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ i : Fin n, prob (edges d n) p (degreeFlag d P i) = δ) (Q : ℕ → Prop) :
    |indicatorLaw (edges d n) p (degreeFlag d P) univ Q - poissonEvent (n*δ) Q| ≤
      starError d k n p δ := by
  have a : 0 ≤ extMass d k n p := cutoff_nonneg hp _ _
  have := hp.1
  have h := dependence_by_coupling hp (star d) (reducedFlag d P) (star_sub d)
    (A := degreeFlag d P) (fun _ => reads_card _ P) (reduced_reads d P) he
    (α := b d*p * extMass d k n p) (β := b d*p*(extMass d k n p)^2)
    (by positivity) (by positivity) (fun _ _ ne => star_change d hp ne hk hP)
    (fun _ _ ne => star_change_joint d hp ne hk hP)
  simpa only [card_univ,Fintype.card_fin,starError] using indicator_tv h hδ univ Q
end RT
