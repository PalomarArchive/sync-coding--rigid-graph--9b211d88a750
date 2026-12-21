module

public import RandomThresholds.Deletion

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma alone_reads (d : Bool) (i : Fin n) : Reads (star d i) (Alone d i) := by
  intro u v h
  rw [alone_hits,alone_hits]
  exact reads_card (star d i) (· = 0) u v h

lemma deleted_reads (d : Bool) (i : Fin n) : Reads (edges d n \ star d i) (deletedGood d i) := by
  intro u v h
  exact forall_congr' fun j => imp_congr_right fun _ =>
    not_congr (reduced_reads d (· ≤ 1) i j u v h)

lemma deleted_joint (d : Bool) (i : Fin n) (p : ℝ) :
    prob (edges d n) p (fun u => Alone d i u ∧ deletedGood d i u) =
      isoProb d n p * prob (edges d n) p (deletedGood d i) := by
  rw [prob_indep p (star_sub d i) sdiff_subset _ (alone_reads d i) (deleted_reads d i),prob_alone]
  exact disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx

theorem joint_degree_identity (d : Bool) (n : ℕ) (p : ℝ) :
    prob (edges d n) p (jointDegree d) = prob (edges d n) p (twoPlus d) +
      ∑ i : Fin n, isoProb d n p * prob (edges d n) p (deletedGood d i) := by
  simp_rw [← deleted_joint]
  unfold prob
  simp_rw [joint_indicator]
  rw [← avg_sum _ _ _ (fun i u => ind (Alone d i u ∧ deletedGood d i u))]
  unfold avg
  simp only [mul_add,sum_add_distrib]

lemma deleted_lower (d : Bool) (i : Fin n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    prob (edges d n) p (twoPlus d) - prob (edges d n) p (deletedGood d i) ≤
      n * (b d*p*extMass d 1 n p) := by
  have e : 0 ≤ extMass d 1 n p := cutoff_nonneg hp _ _
  have := hp.1
  apply (prob_cost _ hp _ _).trans
  have a := cover_bound (edges d n) hp (univ.erase i)
    (fun u => twoPlus d u ∧ ¬deletedGood d i u)
    (fun j u => ¬(degreeFlag d (· ≤ 1) j u ↔ reducedFlag d (· ≤ 1) i j u))
    (b d*p*extMass d 1 n p) (by
      rintro u _ ⟨hu,hb⟩
      unfold deletedGood at hb
      push Not at hb
      obtain ⟨j,ne,h⟩ := hb
      refine ⟨j,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,fun v => ?_⟩
      exact (not_le.mpr (hu j)) (v.mpr h))
    (fun _ hj => star_change d hp (mem_erase.mp hj).1.symm le_rfl (fun _ h => h))
  apply a.trans
  have c := card_le_univ (univ.erase i)
  rw [Fintype.card_fin] at c
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) (by positivity)

lemma deleted_upper (d : Bool) (i : Fin n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    prob (edges d n) p (deletedGood d i) - prob (edges d n) p (twoPlus d) ≤
      lowMass (b d*(n-1)) p := by
  apply (prob_cost _ hp _ _).trans
  rw [← star_card d i,← prob_low p (star_sub d i)]
  apply prob_mono _ _ hp
  rintro u _ ⟨ha,hb⟩
  by_contra! g
  apply hb
  intro j
  by_cases v : i = j
  · subst j; exact g
  · have a := ha j v
    rw [reducedFlag,not_le] at a
    rw [hits,hit_split u (star d j) (star d i)]
    omega

end RT
