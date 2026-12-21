module

public import RandomThresholds.PermutationUnion

@[expose] public section
noncomputable section
namespace RT
open Real Filter Finset Equiv Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {E : Type*}

lemma exp_markov (s : Finset E) (hp : p ∈ Set.Icc (0:ℝ) 1) (B : Finset E → Prop)
    (X : Finset E → ℝ) (nonneg : ∀ u, 0 ≤ X u) {c v : ℝ}
    (low : ∀ u, u ⊆ s → B u → exp c ≤ X u) (mean : avg s p X ≤ exp v) :
    prob s p B ≤ exp (v-c) := by
  rw [exp_sub,le_div_iff₀ (exp_pos _)]
  apply le_trans _ mean
  unfold prob avg
  rw [sum_mul]
  apply sum_le_sum
  intro u hu
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _ hp _)
  by_cases h : B u
  · simpa [ind,h] using low u (mem_powerset.mp hu) h
  · simpa [ind,h] using nonneg u

lemma pgf_keys [DecidableEq E] (s M : Finset E) (p w : ℝ) (hM : M ⊆ s) :
    avg s p (fun u => w^(u ∩ M).card) = (1-p+p*w)^M.card := by
  let z := fun i => if i ∈ M then w else 1
  have eq (u : Finset E) : (∏ i ∈ u, z i) = w^(u ∩ M).card := by
    have e : u.filter (· ∈ M) = u ∩ M := by ext; simp
    unfold z
    rw [← prod_filter,e,prod_const]
  calc
    _ = ∏ i ∈ s, (p*z i + (1-p)) := by
      rw [prod_add (fun i => p*z i) (fun _ => 1-p)]
      apply sum_congr rfl
      intro t ht
      dsimp only
      rw [prod_mul_distrib,prod_const,prod_const,card_sdiff_of_subset (mem_powerset.mp ht),eq,wt]
      ring
    _ = ∏ i ∈ s, (if i ∈ M then 1-p+p*w else 1) := by
      apply prod_congr rfl
      intro i _
      unfold z
      split <;> ring
    _ = _ := by
      have e : s.filter (· ∈ M) = M := by ext i; simp; exact fun h => hM h
      rw [← prod_filter,e,prod_const]

lemma few_keys [DecidableEq E] {s M : Finset E} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hM : M ⊆ s) (r : ℕ) :
    prob s p (fun u => (u ∩ M).card < r) ≤ exp (-(M.card:ℝ)*p/2-(-(r:ℝ))) := by
  apply exp_markov s hp _ (fun u => (exp (-1))^(u ∩ M).card) (fun _ => by positivity)
  · intro u _ h
    rw [← exp_nat_mul,exp_le_exp]
    have lt : ((u ∩ M).card : ℝ) < r := Nat.cast_lt.mpr h
    linarith
  rw [pgf_keys _ _ _ _ hM]
  have h : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [add_one_le_exp 1]
  have up : 1-p+p*exp (-1) ≤ exp (-p/2) := by
    linarith only [mul_le_mul_of_nonneg_left h hp.1,add_one_le_exp (-p/2)]
  have pos : 0 ≤ 1-p+p*exp (-1) :=
    add_nonneg (sub_nonneg.mpr hp.2) (mul_nonneg hp.1 (exp_pos _).le)
  rw [show -(M.card:ℝ)*p/2 = (M.card:ℝ)*(-p/2) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ pos up _

def BigFail (d : Bool) (u : Finset (Edge n)) :=
  ∃ U : Finset (Fin n), n < 5*U.card ∧ (u ∩ touched d U).card < 4*U.card

lemma many_touches (d : Bool) (U : Finset (Fin n)) (hn : 100 ≤ n) (hu : n < 5*U.card) :
    (b d:ℝ)*n*n/15 ≤ (touched d U).card := by
  have h : (100:ℝ) ≤ n := by exact_mod_cast hn
  have k : (n:ℝ) < 5*(U.card:ℝ) := by exact_mod_cast hu
  have le : (U.card:ℝ) ≤ n := by exact_mod_cast (show U.card ≤ n by simpa using card_le_univ U)
  rw [touched_size]
  have g : (n:ℝ)/3 ≤ n-((U.card:ℝ)+1)/2 := by linarith
  have m := mul_le_mul (show (n:ℝ)/5 ≤ U.card by linarith) g (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) (b d))]

theorem big_fail_bound (d : Bool) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hn : 100 ≤ n) (hd : 180 ≤ (b d:ℝ)*n*p) :
    prob (edges d n) p (BigFail d) ≤ exp (-(n:ℝ)) := by
  let S := (univ : Finset (Fin n)).powerset
  let B := fun (U : Finset (Fin n)) (u : Finset (Edge n)) =>
    n < 5*U.card ∧ (u ∩ touched d U).card < 4*U.card
  have e : prob (edges d n) p (BigFail d) ≤ (S.card:ℝ)*exp (-2*n) := by
    apply cover_bound _ hp S _ B
    · rintro u _ ⟨U,h⟩
      exact ⟨U,mem_powerset.mpr (subset_univ _),h⟩
    intro U _
    by_cases h : n < 5*U.card
    · apply le_trans _ ((few_keys hp (touched_sub d U) (4*U.card)).trans _)
      · exact prob_mono _ _ hp (fun _ _ g => g.2)
      apply exp_le_exp.mpr
      have le : (U.card:ℝ) ≤ n := by exact_mod_cast (show U.card ≤ n by simpa using card_le_univ U)
      push_cast
      linarith only [le,mul_le_mul_of_nonneg_right (many_touches d U hn h) hp.1,
        mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) n)]
    · have eq : B U = fun _ => False := by funext u; simp [B,h]
      rw [eq]; simp [prob,ind,avg,(exp_pos _).le]
  have sc : (S.card:ℝ) ≤ exp n := by
    simp only [S,card_powerset,card_univ,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    have h : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) h n
  apply (e.trans (mul_le_mul_of_nonneg_right sc (exp_pos _).le)).trans
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)
end RT
