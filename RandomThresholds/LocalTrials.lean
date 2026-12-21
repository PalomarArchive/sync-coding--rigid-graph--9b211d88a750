module

public import RandomThresholds.EndReduction

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {U T : Finset (Fin n)} {p : ℝ}

lemma few_external {E : Type*} [DecidableEq E] {s M : Finset E} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hM : M ⊆ s) (r : ℕ) :
    prob s p (fun u => (u ∩ M).card ≤ r) ≤ exp (-(M.card:ℝ)*p*3/4 + 3*r) := by
  rw [show -(M.card:ℝ)*p*3/4 + 3*r = -(M.card:ℝ)*p*3/4 - (-3*r) by ring]
  apply exp_markov s hp _ (fun u => (exp (-3))^(u ∩ M).card) (fun _ => by positivity)
  · intro u _ h
    rw [← exp_nat_mul,exp_le_exp]
    have lt : ((u ∩ M).card : ℝ) ≤ r := Nat.cast_le.mpr h
    linarith
  rw [pgf_keys _ _ _ _ hM]
  have h : exp (-3) ≤ 1/4 := by
    rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [add_one_le_exp 3]
  have up : 1-p+p*exp (-3) ≤ exp (-p*3/4) := by
    linarith only [mul_le_mul_of_nonneg_left h hp.1,add_one_le_exp (-p*3/4)]
  have pos : 0 ≤ 1-p+p*exp (-3) :=
    add_nonneg (sub_nonneg.mpr hp.2) (mul_nonneg hp.1 (exp_pos _).le)
  rw [show -(M.card:ℝ)*p*3/4 = (M.card:ℝ)*(-p*3/4) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ pos up _

lemma many_keys {E : Type*} [DecidableEq E] {s M : Finset E} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hM : M ⊆ s) (r : ℕ) :
    prob s p (fun u => r ≤ (u ∩ M).card) ≤ (M.card.choose r:ℝ)*p^r := by
  rw [← card_powersetCard]
  apply cover_bound _ hp _ _ (fun A u => A ⊆ u)
  · intro u _ hu
    obtain ⟨A,hA,h⟩ := exists_subset_card_eq hu
    exact ⟨A,mem_powersetCard.mpr ⟨hA.trans inter_subset_right,h⟩,hA.trans inter_subset_left⟩
  · intro A hA
    obtain ⟨ha,h⟩ := mem_powersetCard.mp hA
    rw [prob_require _ _ (ha.trans hM),h]

def lowAt (u : Finset (Edge n)) (x : Fin n) := hits false u x ≤ 30

def exterior (U T : Finset (Fin n)) := touched false T \ inside U

lemma exterior_sub (U T : Finset (Fin n)) : exterior U T ⊆ edges false n :=
  sdiff_subset.trans (touched_sub _ _)

lemma exterior_size (hu : U.card ≤ 5) (ht : T.card ≤ 2) :
    (T.card:ℝ)*n - 20 ≤ (exterior U T).card := by
  have l : (touched false T).card ≤ (exterior U T).card + (inside U).card := by
    unfold exterior
    exact (card_le_card (show touched false T ⊆ touched false T \ inside U ∪ inside U from by
      intro e he; by_cases g : e ∈ inside U
      · exact mem_union_right _ g
      · exact mem_union_left _ (mem_sdiff.mpr ⟨he,g⟩))).trans (card_union_le _ _)
  have a : ((touched false T).card:ℝ) ≤ (exterior U T).card + ((inside U).card:ℝ) := by exact_mod_cast l
  rw [inside_size,touched_size] at a
  norm_num [b] at a
  have u : (U.card:ℝ) ≤ 5 := by exact_mod_cast hu
  have t : (T.card:ℝ) ≤ 2 := by exact_mod_cast ht
  nlinarith [Nat.cast_nonneg (α := ℝ) U.card,Nat.cast_nonneg (α := ℝ) T.card]

lemma low_exterior {u : Finset (Edge n)} (U : Finset (Fin n))
    (h : ∀ i ∈ T, lowAt u i) : (u ∩ exterior U T).card ≤ 30*T.card := by
  have sub : u ∩ exterior U T ⊆ T.biUnion (fun i => u ∩ star false i) := by
    intro e he
    obtain ⟨hu,hg⟩ := mem_inter.mp he
    obtain ⟨i,hi,hs⟩ := mem_biUnion.mp (mem_sdiff.mp hg).1
    exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hu,hs⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  change (∑ i ∈ T, hits false u i) ≤ _
  exact (sum_le_sum h).trans (by simp [mul_comm])

lemma low_exterior_bound (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : Band n p)
    (hu : U.card ≤ 5) (ht : T.card ≤ 2) :
    prob (edges false n) p (fun u => (u ∩ exterior U T).card ≤ 30*T.card) ≤
      exp (200 - 3*L n*T.card/5) := by
  apply (few_external hp (exterior_sub U T) _).trans
  rw [exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
  have e : (T.card:ℝ) ≤ 2 := by exact_mod_cast ht
  linarith only [mul_le_mul_of_nonneg_right (exterior_size hu ht) hp.1,
    mul_le_mul_of_nonneg_right hs.1 (Nat.cast_nonneg (α := ℝ) T.card),hp.2,e]
end RT
