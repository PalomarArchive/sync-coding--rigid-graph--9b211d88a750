module

public import RandomThresholds.IndicatorCoupling

@[expose] public section
noncomputable section
namespace RT
open Real Finset
open scoped Classical

variable {n : ℕ} {p : ℝ} {i j : Fin n} {d : Bool} {k : ℕ} {P : ℕ → Prop}

def cutoffMass (k m : ℕ) (p : ℝ) := if k = 0 then (1-p)^m else lowMass m p
def extMass (d : Bool) (k n : ℕ) (p : ℝ) := cutoffMass k (b d*(n-2)) p

lemma cutoff_prob {E : Type*} [DecidableEq E] {s T : Finset E} (ht : T ⊆ s)
    (p : ℝ) (hk : k ≤ 1) :
    prob s p (fun u => (u ∩ T).card ≤ k) = cutoffMass k T.card p := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · simp only [Nat.le_zero,cutoffMass,ite_true,prob_count p ht 0]
    simp
  · exact prob_low p ht

lemma cutoff_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) (m k : ℕ) : 0 ≤ cutoffMass k m p := by
  have := hp.1
  have hq := sub_nonneg.mpr hp.2
  unfold cutoffMass lowMass oneMass
  split <;> positivity

def degreeFlag (d : Bool) (P : ℕ → Prop) (i : Fin n) (u : Finset (Edge n)) := P (hits d u i)

def reducedFlag (d : Bool) (P : ℕ → Prop) (i j : Fin n) (u : Finset (Edge n)) :=
  P (u ∩ (star d j \ star d i)).card

lemma reduced_reads (d : Bool) (P : ℕ → Prop) (i j : Fin n) :
    Reads (edges d n \ star d i) (reducedFlag d P i j) := by
  intro u v e
  apply reads_card _ P u v
  intro x hx
  obtain ⟨g,h⟩ := mem_sdiff.mp hx
  exact e _ (mem_sdiff.mpr ⟨star_sub d j g,h⟩)

lemma reduced_size (d : Bool) (ne : i ≠ j) :
    (star d j \ star d i).card = b d*(n-2) := by
  rw [show star d j \ star d i = star d j \ (star d j ∩ star d i) by ext; simp,
    card_sdiff_of_subset inter_subset_left,star_card,star_pair d ne.symm]
  cases d <;> norm_num [b] <;> omega

lemma star_witness (hP : ∀ a, P a → a ≤ k) {u : Finset (Edge n)}
    (h : ¬(degreeFlag d P j u ↔ reducedFlag d P i j u)) :
    1 ≤ (u ∩ (star d i ∩ star d j)).card ∧ (u ∩ (star d j \ star d i)).card ≤ k := by
  unfold degreeFlag reducedFlag hits at h
  rw [hit_split u (star d j) (star d i),inter_comm (star d j)] at h
  constructor
  · by_contra! g
    rw [Nat.lt_one_iff.mp g,zero_add] at h
    exact h Iff.rfl
  · by_contra! g
    exact h (iff_of_false (fun r => by have := hP _ r; omega)
      (fun r => g.not_ge (hP _ r)))

lemma external_mass (d : Bool) (ne : i ≠ j) (p : ℝ) (hk : k ≤ 1) :
    prob (edges d n) p (fun u => (u ∩ (star d j \ star d i)).card ≤ k) =
      extMass d k n p := by
  rw [cutoff_prob (sdiff_subset.trans (star_sub d j)) p hk,reduced_size d ne]
  rfl

lemma shared_mass (d : Bool) (ne : i ≠ j) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    prob (edges d n) p (fun u => 1 ≤ (u ∩ (star d i ∩ star d j)).card) ≤ b d*p := by
  simpa only [star_pair d ne,show (b d).choose 1 = b d by cases d <;> decide,pow_one] using
    many_keys hp (show star d i ∩ star d j ⊆ edges d n from inter_subset_left.trans (star_sub _ _)) 1
end RT
