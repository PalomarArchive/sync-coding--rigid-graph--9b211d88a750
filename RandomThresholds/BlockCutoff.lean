module

public import RandomThresholds.ExplicitTable

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma LargeSize.block_quarter (h : LargeSize n) : blockRate n ≤ 1/4 := by
  have a := h.subunit
  rw [show (18:ℕ) = 2 + 16 by decide,pow_add,mul_assoc] at a
  have z : 24 ≤ L n^2 := by nlinarith [h.high]
  linarith only [h.block_num,a,mul_le_mul_of_nonneg_right z
    (mul_nonneg (pow_nonneg h.positive.le 16) (symRate_pos n).le)]

lemma LargeSize.not_tiny (h : LargeSize n) {W : Finset (Fin n)} (hw : ¬Tiny W) :
    L n ≤ W.card := by
  by_contra! bad
  apply hw
  apply (mul_le_mul_of_nonneg_right bad.le (pow_nonneg h.positive.le 16)).trans
  rw [mul_comm,← pow_succ]
  exact (pow_le_pow_right₀ (by linarith [h.high]) (by decide : 17 ≤ 33)).trans h.growth

theorem LargeSize.block_tail (o : LargeSize n) (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : Band n p)
    (D : Finset (Fin n) → Finset (Fin n) → Finset (Edge n)) :
    prob (edges false n) p (BlockFailure D) ≤ symRate n := by
  have hl : 500 ≤ L n := by linarith [o.high]
  have r : 0 ≤ blockRate n := by unfold blockRate; positivity
  apply geo_profile hp _ (badBlock D) (fun _ _ h => h)
  intro W hw
  by_cases ht : Tiny W
  · have e (u) : ¬ badBlock D W u := fun h => h.1 ht
    simp [prob,avg,ind,e]
    exact (symRate_pos n).le
  apply le_trans _ (geo_large o.rate (o.not_tiny ht) r o.block_quarter)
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

end RT
