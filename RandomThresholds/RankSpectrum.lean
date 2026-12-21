module

public import RandomThresholds.EndoRank

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {R : Network (Fin n)} {f : Fin n → Fin n} {u : Finset (Edge n)}
variable {x y z w : Fin n} {i j : Edge n} {S : Finset (Edge n)}

theorem RetractionSystem.rank_spectrum (o : RetractionSystem R) (loop : Loopless R)
    (k : ℕ) :
    (∃ f, Pres R f ∧ n-mapRank f = k) ↔ k ≤ Z R := by
  constructor
  · rintro ⟨f,e,rfl⟩
    obtain ⟨g,⟨a,b⟩,t⟩ := retract_lower_rank e
    exact (Nat.sub_le_sub_left t n).trans ((rank_loss b).le.trans (o.max_moved a b))
  · intro a
    obtain ⟨f,⟨b,c⟩,e⟩ := (o.moved_iff loop k).mpr a
    exact ⟨f,b,(rank_loss c).trans e⟩

theorem RetractionSystem.defect (o : RetractionSystem R) (loop : Loopless R) :
    rankDefect R = Z R := by
  obtain ⟨g,⟨a,b⟩,t⟩ := endoRank_attained R
  apply le_antisymm
  · exact (o.rank_spectrum loop _).mp ⟨g,a,by rw [rankDefect,t]⟩
  · obtain ⟨f,e,h⟩ := (o.rank_spectrum loop (Z R)).mpr le_rfl
    exact h.ge.trans (Nat.sub_le_sub_left (endoRank_min e) n)

theorem RetractionSystem.rank (o : RetractionSystem R) (loop : Loopless R) :
    endoRank R + Z R = n := by
  obtain ⟨g,_,t⟩ := endoRank_attained R
  rw [← o.defect loop,rankDefect]
  exact Nat.add_sub_of_le (t.ge.trans (mapRank_le g))

theorem core_iff_no_defect : Core R ↔ rankDefect R = 0 := by
  rw [core_iff_no_retraction]
  constructor
  · intro v
    obtain ⟨f,⟨a,b⟩,t⟩ := endoRank_attained R
    have e : f = id := by_contra fun h => v ⟨f,a,b,h⟩
    rw [rankDefect,← t,rank_loss b,moved_zero]
    exact e
  · rintro v ⟨f,a,b,e⟩
    have c := Nat.sub_le_sub_left (endoRank_min a) n
    rw [rank_loss b,← rankDefect,v] at c
    exact e (moved_zero.mp (Nat.eq_zero_of_le_zero c))

end RT
