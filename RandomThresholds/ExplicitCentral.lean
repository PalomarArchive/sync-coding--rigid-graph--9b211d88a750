module

public import RandomThresholds.ExplicitRate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateOrder.thousands (o : RateOrder n) : 2000*L n ≤ n := by
  have e := pow_le_pow_right₀ (by linarith [o.large] : 1 ≤ L n) (show 2 ≤ 4 by decide)
  linarith only [e,mul_le_mul_of_nonneg_right o.large o.pos.le,o.bulk,o.pos]

lemma RateOrder.central_cost (o : RateOrder n) : centralError n ≤ 4/(n:ℝ) := by
  have hn := o.order2
  have e : degreeError n ≤ 1/(n:ℝ) := by
    rw [degreeError,← exp_log_inv (by omega),← exp_L (show 0 < n by omega),← exp_add,exp_L (by omega), exp_le_exp]
    linarith only [o.large,o.thousands]
  rw [centralError,exp_log_inv (by omega)]
  exact (add_le_add (add_le_add (le_refl _) e) (geo_error_bound hn)).trans_eq (by ring)

theorem RateOrder.central_bound (o : RateOrder n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : L n^4 ≤ n*min p (1-p)) : 1-4/(n:ℝ) ≤ law false n p Core := by
  have hn := o.order2
  have hl : 1 ≤ L n := by linarith [o.large]
  have hu := cap_upper hl
  apply (sub_le_sub_left o.central_cost 1).trans
  apply central_graph_bound hp hn hl (by linarith [cap_lower n]) (by linarith [o.thousands])
  apply le_trans _ h
  have he := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (cliqueCap n)) hu 2
  linarith only [mul_le_mul_of_nonneg_right he o.pos.le,
    mul_le_mul_of_nonneg_right (show 289000 ≤ L n by linarith [o.large]) (pow_nonneg o.pos.le 3)]

theorem RateOrder.mutual_bound (o : RateOrder n) : ∀ p ∈ Set.Icc (1/2:ℝ) 1,
    L n^4 ≤ n*(1-p) → 1-4/(n:ℝ) ≤ law true n p Core := by
  have e := o.bulk
  intro p hp h
  have nn : p ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hp.1],hp.2⟩
  apply le_trans _ (core_transfer n nn).2
  apply o.central_bound ⟨sq_nonneg p,pow_le_one₀ nn.1 hp.2⟩
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  exact le_min (e.trans (mul_le_mul_of_nonneg_left (by nlinarith [hp.1]) (Nat.cast_nonneg _)))
    (h.trans (mul_le_mul_of_nonneg_left (by nlinarith [hp.1,hp.2]) (Nat.cast_nonneg _)))

end RT
