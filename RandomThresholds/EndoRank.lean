module

public import RandomThresholds.FoldSupports

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {R : Network (Fin n)} {f : Fin n → Fin n} {u : Finset (Edge n)}
variable {x y z w : Fin n} {i j : Edge n} {S : Finset (Edge n)}

def mapRank (f : Fin n → Fin n) := (univ.image f).card

lemma mapRank_le (f : Fin n → Fin n) : mapRank f ≤ n := by
  simpa [mapRank] using card_le_univ (univ.image f)

lemma mapRank_fixed (a : Idempotent f) : mapRank f = (fixed f).card := by
  have h : univ.image f = fixed f := by
    ext x
    rw [mem_image,mem_fixed]
    constructor
    · rintro ⟨y,_,rfl⟩
      exact a y
    · exact fun e => ⟨x,mem_univ _,e⟩
  rw [mapRank,h]

lemma rank_loss (a : Idempotent f) : n-mapRank f = (moved f).card := by
  rw [mapRank_fixed a]
  have := fixed_moved f
  omega

lemma iterate_rank (f : Fin n → Fin n) {k : ℕ} (h : 0 < k) :
    mapRank (f^[k]) ≤ mapRank f := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  apply card_le_card
  intro z hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  rw [Function.iterate_succ_apply']
  exact mem_image_of_mem _ (mem_univ _)

theorem retract_lower_rank (e : Pres R f) :
    ∃ g, RetractMap R g ∧ mapRank g ≤ mapRank f := by
  obtain ⟨m,hm,t⟩ := positive_idempotent f
  exact ⟨f^[m],⟨e.iter m,t⟩,iterate_rank f hm⟩

lemma exists_endo_rank (R : Network (Fin n)) : ∃ k, ∃ f, Pres R f ∧ mapRank f = k :=
  ⟨_,id,fun _ _ h => h,rfl⟩

def endoRank (R : Network (Fin n)) : ℕ := Nat.find (exists_endo_rank R)

def rankDefect (R : Network (Fin n)) : ℕ := n-endoRank R

lemma endoRank_min (e : Pres R f) : endoRank R ≤ mapRank f :=
  Nat.find_min' (exists_endo_rank R) ⟨f,e,rfl⟩

theorem endoRank_attained (R : Network (Fin n)) :
    ∃ g, RetractMap R g ∧ mapRank g = endoRank R := by
  obtain ⟨f,h,e⟩ := Nat.find_spec (exists_endo_rank R)
  obtain ⟨g,t,b⟩ := retract_lower_rank h
  exact ⟨g,t,le_antisymm (b.trans_eq e) (endoRank_min t.1)⟩

end RT
