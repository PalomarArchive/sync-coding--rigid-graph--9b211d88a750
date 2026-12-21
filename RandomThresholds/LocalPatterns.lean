module

public import RandomThresholds.LocalTrials

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n k : ℕ} {U T : Finset (Fin n)} {p : ℝ}

def localCost (n : ℕ) := (2:ℝ)^10 * L n^24 * exp (200 - L n/5)

lemma local_scale_bound (hn : 0 < n) (hl : 1 ≤ L n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hs : Band n p) (hk : k ≤ 5) {j : ℕ} (hj : j ≤ 2) (e : j ≤ k) :
    (n:ℝ)^k * ((2:ℝ)^10 * p^(k+1-j) * exp (200 - 3*L n*j/5)) ≤ localCost n := by
  let m := k+1-j
  have hm : m+j = k+1 := by unfold m;omega
  have hj' : (j:ℝ) ≤ 2 := by exact_mod_cast hj
  have em : (m:ℝ)+j = k+1 := by exact_mod_cast hm
  have l : 0 ≤ L n := by linarith
  have pp : p ≤ L n^4 * exp (-L n) := by
    rw [exp_neg,exp_L hn,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact (mul_comm _ _).le.trans hs.2
  have g : (n:ℝ)^k * (p^m * exp (200 - 3*L n*j/5)) ≤
      L n^24 * exp (200 - L n/5) := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hp.1 pp m) (exp_pos _).le) (by positivity : (0:ℝ) ≤ (n:ℝ)^k)).trans
    rw [mul_pow,← pow_mul,← exp_nat_mul,
      show (n:ℝ)^k = exp (k*L n) by rw [exp_nat_mul,exp_L hn]]
    rw [mul_assoc (L n ^ (4*m)),mul_left_comm _ (L n ^ (4*m)),← exp_add,← exp_add]
    exact mul_le_mul (pow_le_pow_right₀ hl (by omega : 4*m ≤ 24))
      (exp_le_exp.mpr (by linarith only [congrArg (fun a => a*L n) em,
        mul_le_mul_of_nonneg_right hj' l])) (exp_pos _).le (by positivity)
  unfold localCost
  change (n:ℝ)^k * ((2:ℝ)^10 * p^m * _) ≤ _
  linarith only [g]

def pattern (U T : Finset (Fin n)) (u : Finset (Edge n)) :=
  T.card ≤ 2 ∧ (∀ i ∈ T, lowAt u i) ∧ U.card < (u ∩ inside U).card + T.card

lemma pattern_bound (hn : 0 < n) (hl : 1 ≤ L n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hs : Band n p) (hu : U.card ≤ 5) (ht : T ⊆ U) :
    (n:ℝ)^U.card * prob (edges false n) p (pattern U T) ≤ localCost n := by
  have l : 0 ≤ localCost n := by unfold localCost; positivity
  by_cases a : T.card ≤ 2
  · let m := U.card+1-T.card
    have e := prob_indep p (inside_sub U) (exterior_sub U T)
      (show Disjoint (inside U) (exterior U T) from
        disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 h)
      (reads_card (inside U) (fun k => m ≤ k))
      (reads_card (exterior U T) (fun k => k ≤ 30*T.card))
    have cost : ((inside U).card.choose m:ℝ) ≤ 2^10 := by
      have r : (inside U).card ≤ 10 := by
        rw [inside_card]
        exact (Nat.choose_le_choose 2 hu).trans (by decide)
      have b := card_le_card (show powersetCard m (inside U) ⊆ (inside U).powerset from
        fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1)
      rw [card_powersetCard,card_powerset] at b
      exact_mod_cast b.trans (Nat.pow_le_pow_right (by decide : 0 < 2) r)
    apply le_trans _ (local_scale_bound hn hl hp hs hu a (card_le_card ht))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (le_trans e.le _)
    · apply prob_mono _ _ hp
      intro u _ h
      exact ⟨Nat.sub_le_iff_le_add.mpr h.2.2,low_exterior U h.2.1⟩
    · exact mul_le_mul ((many_keys hp (inside_sub U) m).trans
        (mul_le_mul_of_nonneg_right cost (pow_nonneg hp.1 _))) (low_exterior_bound hp hs hu a)
        (prob_bounds _ _ hp _).1 (by have := hp.1; positivity)
  · have e (u : Finset (Edge n)) : ¬ pattern U T u := fun h => a h.1
    simpa [prob,avg,ind,e] using l

def localFailure (k : ℕ) (u : Finset (Edge n)) :=
  ∃ U ∈ powersetCard k (univ : Finset (Fin n)), ∃ T ∈ U.powerset, pattern U T u

lemma local_failure_bound (hn : 0 < n) (hl : 1 ≤ L n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hs : Band n p) (hk : k ≤ 5) :
    prob (edges false n) p (localFailure k) ≤ 2^5 * localCost n := by
  let S := powersetCard k (univ : Finset (Fin n))
  have pos : (0:ℝ)<n^k := by positivity
  have l : 0 ≤ localCost n := by unfold localCost; positivity
  have a : prob (edges false n) p (localFailure k) ≤ S.card * (2^5*(localCost n/n^k)) := by
    apply cover_bound _ hp _ _ (fun U u => ∃ T ∈ U.powerset, pattern U T u) _ (fun _ _ h => h)
    intro U hU
    have e := (mem_powersetCard.mp hU).2
    have h : U.card ≤ 5 := e.le.trans hk
    have c : (U.powerset.card:ℝ) ≤ 2^5 := by
      rw [card_powerset]
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h
    apply le_trans _ (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ localCost n/n^k))
    apply cover_bound _ hp _ _ (pattern U) _ (fun _ _ h => h)
    intro T hT
    rw [le_div_iff₀ pos,mul_comm,← e]
    exact pattern_bound hn hl hp hs h (mem_powerset.mp hT)
  have c : (S.card:ℝ) ≤ n^k := by
    rw [show S.card = n.choose k by simp [S]]
    exact_mod_cast Nat.choose_le_pow n k
  apply a.trans
  apply (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 2^5*(localCost n/n^k))).trans
  exact le_of_eq (by field_simp)
end RT
