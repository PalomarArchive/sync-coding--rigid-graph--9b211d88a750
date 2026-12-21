module

public import RandomThresholds.ShortPoisson

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}

variable {k : ℕ} {U T : Finset (Fin n)}

lemma exterior_size (hu : U.card ≤ 8) (ht : T.card ≤ 3) :
    (T.card:ℝ)*n - 40 ≤ (exterior U T).card := by
  have l : (touched false T).card ≤ (exterior U T).card + (inside U).card := by
    unfold exterior
    exact (card_le_card (show touched false T ⊆ touched false T \ inside U ∪ inside U from by
      intro e he; by_cases g : e ∈ inside U
      · exact mem_union_right _ g
      · exact mem_union_left _ (mem_sdiff.mpr ⟨he,g⟩))).trans (card_union_le _ _)
  have a : ((touched false T).card:ℝ) ≤ (exterior U T).card + ((inside U).card:ℝ) := by exact_mod_cast l
  rw [inside_size,touched_size] at a
  norm_num [b] at a
  have u : (U.card:ℝ) ≤ 8 := by exact_mod_cast hu
  have t : (T.card:ℝ) ≤ 3 := by exact_mod_cast ht
  nlinarith [Nat.cast_nonneg (α := ℝ) U.card,Nat.cast_nonneg (α := ℝ) T.card]

lemma low_exterior_bound (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : L n ≤ n*p)
    (hu : U.card ≤ 8) (ht : T.card ≤ 3) :
    prob (edges false n) p (fun u => (u ∩ exterior U T).card ≤ 30*T.card) ≤
      exp (310 - 3*L n*T.card/4) := by
  apply (few_external hp (exterior_sub U T) _).trans
  rw [exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
  have e : (T.card:ℝ) ≤ 3 := by exact_mod_cast ht
  linarith only [mul_le_mul_of_nonneg_right (exterior_size hu ht) hp.1,
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) T.card),hp.2,e]
def localCost (n : ℕ) := (2:ℝ)^28 * L n^40 * exp (310 - 5*L n/4)

lemma local_scale_bound (hn : 0 < n) (hl : 1 ≤ L n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (_hs : L n ≤ n*p) (hh : n*p ≤ L n^4) (hk : k ≤ 8) {j : ℕ} (hj : j ≤ 3) (e : j ≤ k) :
    (n:ℝ)^k * ((2:ℝ)^28 * p^(k+2-j) * exp (310 - 3*L n*j/4)) ≤ localCost n := by
  let m := k+2-j
  have hm : m+j = k+2 := by unfold m;omega
  have hj' : (j:ℝ) ≤ 3 := by exact_mod_cast hj
  have em : (m:ℝ)+j = k+2 := by exact_mod_cast hm
  have l : 0 ≤ L n := by linarith
  have pp : p ≤ L n^4 * exp (-L n) := by
    rw [exp_neg,exp_L hn,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact (mul_comm _ _).le.trans hh
  have g : (n:ℝ)^k * (p^m * exp (310 - 3*L n*j/4)) ≤
      L n^40 * exp (310 - 5*L n/4) := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hp.1 pp m) (exp_pos _).le) (by positivity : (0:ℝ) ≤ (n:ℝ)^k)).trans
    rw [mul_pow,← pow_mul,← exp_nat_mul,
      show (n:ℝ)^k = exp (k*L n) by rw [exp_nat_mul,exp_L hn]]
    rw [mul_assoc (L n ^ (4*m)),mul_left_comm _ (L n ^ (4*m)),← exp_add,← exp_add]
    exact mul_le_mul (pow_le_pow_right₀ hl (by omega : 4*m ≤ 40))
      (exp_le_exp.mpr (by linarith only [congrArg (fun a => a*L n) em,
        mul_le_mul_of_nonneg_right hj' l])) (exp_pos _).le (by positivity)
  unfold localCost
  change (n:ℝ)^k * ((2:ℝ)^28 * p^m * _) ≤ _
  linarith only [g]

def pattern (U T : Finset (Fin n)) (u : Finset (Edge n)) :=
  T.card ≤ 3 ∧ (∀ i ∈ T, lowAt u i) ∧ U.card+1 < (u ∩ inside U).card + T.card

lemma pattern_bound (hn : 0 < n) (hl : 1 ≤ L n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hs : L n ≤ n*p) (hh : n*p ≤ L n^4) (hu : U.card ≤ 8) (ht : T ⊆ U) :
    (n:ℝ)^U.card * prob (edges false n) p (pattern U T) ≤ localCost n := by
  have l : 0 ≤ localCost n := by unfold localCost; positivity
  by_cases a : T.card ≤ 3
  · let m := U.card+2-T.card
    have e := prob_indep p (inside_sub U) (exterior_sub U T)
      (show Disjoint (inside U) (exterior U T) from
        disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 h)
      (reads_card (inside U) (fun k => m ≤ k))
      (reads_card (exterior U T) (fun k => k ≤ 30*T.card))
    have cost : ((inside U).card.choose m:ℝ) ≤ 2^28 := by
      have r : (inside U).card ≤ 28 := by
        rw [inside_card]
        exact (Nat.choose_le_choose 2 hu).trans (by decide)
      have b := card_le_card (show powersetCard m (inside U) ⊆ (inside U).powerset from
        fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1)
      rw [card_powersetCard,card_powerset] at b
      exact_mod_cast b.trans (Nat.pow_le_pow_right (by decide : 0 < 2) r)
    apply le_trans _ (local_scale_bound hn hl hp hs hh hu a (card_le_card ht))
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
    (hs : L n ≤ n*p) (hh : n*p ≤ L n^4) (hk : k ≤ 8) :
    prob (edges false n) p (localFailure k) ≤ 2^8 * localCost n := by
  let S := powersetCard k (univ : Finset (Fin n))
  have pos : (0:ℝ)<n^k := by positivity
  have l : 0 ≤ localCost n := by unfold localCost; positivity
  have a : prob (edges false n) p (localFailure k) ≤ S.card * (2^8*(localCost n/n^k)) := by
    apply cover_bound _ hp _ _ (fun U u => ∃ T ∈ U.powerset, pattern U T u) _ (fun _ _ h => h)
    intro U hU
    have e := (mem_powersetCard.mp hU).2
    have h : U.card ≤ 8 := e.le.trans hk
    have c : (U.powerset.card:ℝ) ≤ 2^8 := by
      rw [card_powerset]
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h
    apply le_trans _ (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ localCost n/n^k))
    apply cover_bound _ hp _ _ (pattern U) _ (fun _ _ h => h)
    intro T hT
    rw [le_div_iff₀ pos,mul_comm,← e]
    exact pattern_bound hn hl hp hs hh h (mem_powerset.mp hT)
  have c : (S.card:ℝ) ≤ n^k := by
    rw [show S.card = n.choose k by simp [S]]
    exact_mod_cast Nat.choose_le_pow n k
  apply a.trans
  apply (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 2^8*(localCost n/n^k))).trans
  exact le_of_eq (by field_simp)
def Safe {n : ℕ} (u : Finset (Edge n)) :=
  ∀ U : Finset (Fin n), U.card ≤ 8 → ∀ T ⊆ U, T.card ≤ 3 →
    (∀ i ∈ T, lowAt u i) → (u ∩ inside U).card + T.card ≤ U.card+1

theorem local_bound {n : ℕ} {p : ℝ} (hn : 0 < n) (hl : 1 ≤ L n)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : L n ≤ n*p) (hh : n*p ≤ L n^4) :
    prob (edges false n) p (fun u => ¬Safe u) ≤ 9*(2^8*localCost n) := by
  have e := cover_bound (edges false n) hp (range 9) (fun u => ¬ Safe u)
    localFailure (2^8*localCost n) (by
      intro u _ g
      unfold Safe at g
      push Not at g
      obtain ⟨U,hU,T,ht,ct,h,e⟩ := g
      exact ⟨U.card,mem_range.mpr (by omega),U,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
        T,mem_powerset.mpr ht,ct,h,e⟩)
    (fun _ h => local_failure_bound hn hl hp hs hh (by rw [mem_range] at h;omega))
  simpa only [card_range,Nat.cast_ofNat] using e

variable {n : ℕ} {u : Finset (Edge n)}

theorem local_clique (h : Safe u) : CliqueLimit (net false u) 3 := by
  intro S hs
  by_contra! e
  obtain ⟨U,hu,g⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
  have a := h U (by omega) ∅ (empty_subset _) (by simp) (by simp)
  rw [inter_eq_right.mpr (clique_iff.mp (hs.sub hu)),inside_card,g] at a
  norm_num [Nat.choose] at a

lemma local_cost (h : LargeSize n) : localCost n ≤ 1/(n:ℝ) := by
  have := h.size
  rw [one_div,← exp_L (by omega),← exp_neg]
  unfold localCost
  have i : (2:ℝ)^28 ≤ exp 28 := by
    have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) 28
    rw [← exp_nat_mul] at v
    norm_num at v ⊢
    exact v
  rw [mul_comm ((2:ℝ)^28),mul_assoc]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right i (exp_pos _).le)
    (by positivity : 0 ≤ L n^40)).trans
  rw [← exp_add]
  apply h.pow_exp
  norm_num
  linarith [h.ratio,h.high]

theorem Window.safe (h : Window n C w p) :
    prob (edges false n) p (fun u => ¬ Safe u) ≤ 2304/n := by
  have := h.big.size
  apply (local_bound (by omega) (by linarith [h.big.high]) h.unit h.lo h.band.2).trans
  rw [show (2304:ℝ)/n = 9*(2^8*(1/(n:ℝ))) by ring]
  gcongr
  exact local_cost h.big

end RT.Short

