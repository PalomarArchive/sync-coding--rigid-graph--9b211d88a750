module

public import RandomThresholds.MixedStars

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma prob_flag_zero (d : Bool) (i : Fin n) (p : ℝ) :
    prob (edges d n) p (degreeFlag d (· = 0) i) = isoProb d n p := by
  unfold degreeFlag hits
  simp only [prob_count p (star_sub d i) 0,star_card,isoProb]
  simp

lemma prob_flag_one (d : Bool) (i : Fin n) (p : ℝ) :
    prob (edges d n) p (degreeFlag d (· = 1) i) = oneMass (b d*(n-1)) p := by
  unfold degreeFlag hits
  rw [prob_one p (star_sub d i),star_card]

def mixedFault (d : Bool) (i : Fin n) (S : Finset (Fin n)) (u : Finset (Edge n)) :=
  starChanged d (· = 0) i S u ∨
    (degreeFlag d (· = 1) i u ∨ starChanged d (· = 1) i (univ.erase i) u)

lemma mixed_fault_cost (d : Bool) (hp : p ∈ Set.Icc (0:ℝ) 1)
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    let a := n*(b d*p*extMass d 1 n p)
    let g := n*(b d*p*(extMass d 1 n p)^2)
    prob (edges d n) p (mixedFault d i S) ≤ a+(oneMass (b d*(n-1)) p + a) ∧
    prob (edges d n) p (fun u => degreeFlag d (· = 0) i u ∧ mixedFault d i S u) ≤ g+g := by
  have x := star_changed_cost d hp (P:=(· = 0)) (by intro j hj;omega) hi
  have y := star_changed_cost d hp (P:=(· = 1)) (fun _ h => h.le)
    (notMem_erase i (univ : Finset (Fin n)))
  refine ⟨(prob_or_le _ hp _ _).trans (add_le_add x.1
    ((prob_or_le _ hp _ _).trans (add_le_add (prob_flag_one d i p).le y.1))),?_⟩
  apply le_trans _ (paired_change hp x.2 y.2)
  apply prob_mono _ _ hp
  rintro u _ ⟨a,v|b|c⟩
  · exact ⟨a,Or.inl v⟩
  · exact False.elim (Nat.zero_ne_one ((show hits d u i = 0 from a).symm.trans b))
  · exact ⟨a,Or.inr c⟩

def mixedCost (d : Bool) (n : ℕ) (p : ℝ) :=
  let a := n*(b d*p*extMass d 1 n p)
  let g := n*(b d*p*(extMass d 1 n p)^2)
  g+g+isoProb d n p*(a+(oneMass (b d*(n-1)) p+a))

theorem mixed_dependence (d : Bool) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    MarkedDependence (edges d n) p (degreeFlag d (· = 0)) (J d) (isoProb d n p)
      (mixedCost d n p) := by
  intro S i hi P
  obtain ⟨a,b⟩ := mixed_fault_cost d hp hi
  have v := marked_reads S (univ.erase i) (reduced_reads d (· = 0) i)
    (reduced_reads d (· = 1) i) P
  have h : Reads (star d i) (degreeFlag d (· = 0) i) := reads_card _ (· = 0)
  apply event_decouple hp (star_sub d i) h v (prob_flag_zero d i p) a b
  intro u e
  obtain ⟨x,w⟩ := not_or.mp e
  obtain ⟨y,z⟩ := not_or.mp w
  unfold starChanged at x z
  rw [not_not.mp x,leaf_count_erase d i u y,not_not.mp z]

end RT
