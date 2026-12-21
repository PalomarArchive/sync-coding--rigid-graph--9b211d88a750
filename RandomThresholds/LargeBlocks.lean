module

public import RandomThresholds.DenseSmall

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {M : Finset (Edge n)} {k : ℕ}

def blockRate (n : ℕ) := exp 1 * L n^16 * 2 * exp (-(L n/100))

lemma blockRate_zero : Tendsto blockRate atTop (𝓝 0) := by
  have g := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 16).comp
    (log_top.atTop_div_const (by norm_num : (0:ℝ)<100))).const_mul (exp 1 * 2 * 100^16)
  rw [mul_zero] at g
  apply g.congr'
  exact Eventually.of_forall fun n => by simp only [Function.comp_apply,blockRate];ring

lemma block_rare (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : Band n p) (hl : 500 ≤ L n)
    (hk : 0 < k) (hm : M ⊆ edges false n) (hc : n*k ≤ 24*M.card) :
    prob (edges false n) p (fun u => (u ∩ M).card ≤ 2*k) ≤ exp (-(L n/100))^k := by
  apply le_trans _ (few_keys hp hm (2*k+1) |>.trans _)
  · exact prob_mono _ _ hp fun _ _ h => Nat.lt_succ_of_le h
  · rw [← exp_nat_mul,exp_le_exp]
    push_cast
    have a : (n:ℝ)*k ≤ 24*M.card := by exact_mod_cast hc
    have b : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith only [mul_le_mul_of_nonneg_right a hp.1,
      mul_le_mul_of_nonneg_right hs.1 (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) k),b]

def badBlock (D : Finset (Fin n) → Finset (Fin n) → Finset (Edge n))
    (W : Finset (Fin n)) (u : Finset (Edge n)) :=
  ¬ Tiny W ∧ ∃ T ∈ W.powerset, D W T ⊆ edges false n ∧
    n*W.card ≤ 24*(D W T).card ∧ (u ∩ D W T).card ≤ 2*W.card

def BlockFailure (D : Finset (Fin n) → Finset (Fin n) → Finset (Edge n))
    (u : Finset (Edge n)) := ∃ W : Finset (Fin n), W.Nonempty ∧ badBlock D W u

lemma block_bound (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : Band n p) (hl : 500 ≤ L n)
    (D : Finset (Fin n) → Finset (Fin n) → Finset (Edge n)) (hr : blockRate n < 1) :
    prob (edges false n) p (BlockFailure D) ≤ blockRate n / (1-blockRate n) := by
  have r : 0 ≤ blockRate n := by unfold blockRate; positivity
  apply geo_sets hp r hr _ (badBlock D) (fun _ _ h => h)
  intro W hw
  by_cases ht : Tiny W
  · have e (u) : ¬ badBlock D W u := fun h => h.1 ht
    simp [prob,avg,ind,e,pow_nonneg r]
  let A := fun T u => D W T ⊆ edges false n ∧
    n*W.card ≤ 24*(D W T).card ∧ (u ∩ D W T).card ≤ 2*W.card
  have b := cover_bound (edges false n) hp W.powerset (badBlock D W) A
    (exp (-(L n/100))^W.card) (fun _ _ h => h.2) (by
      intro T _
      by_cases e : D W T ⊆ edges false n ∧ n*W.card ≤ 24*(D W T).card
      · apply le_trans _ (block_rare hp hs hl hw e.1 e.2)
        exact prob_mono _ _ hp fun _ _ h => h.2.2
      · have g (u) : ¬ A T u := fun h => e ⟨h.1,h.2.1⟩
        simp [prob,avg,ind,g,pow_nonneg (exp_pos _).le])
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_pow] at b
  apply (mul_le_mul (choose_exp n W.card hw) b (prob_bounds _ _ hp _).1 (by positivity)).trans
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  unfold blockRate
  have e : exp 1 * n / (W.card:ℝ) ≤ exp 1 * L n^16 := by
    rw [div_le_iff₀ (by positivity)]
    unfold Tiny at ht
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge ht) (exp_pos 1).le]
  rw [mul_assoc (exp 1 * L n^16)]
  exact mul_le_mul_of_nonneg_right e (by positivity)

theorem block_failure_zero {p : ℕ → ℝ} (hp : Valid p) (hs : ∀ᶠ n in atTop, Band n (p n))
    (D : ∀ n, Finset (Fin n) → Finset (Fin n) → Finset (Edge n)) :
    Tendsto (fun n => prob (edges false n) (p n) (BlockFailure (D n))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (geo_limit blockRate_zero)
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  filter_upwards [hs,log_top.eventually (eventually_ge_atTop 500),
    blockRate_zero.eventually (gt_mem_nhds zero_lt_one)] with n e l h
  exact block_bound (hp.closed n) e l _ h
end RT
