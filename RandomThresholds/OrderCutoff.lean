module

public import RandomThresholds.PoissonQuarter

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

/-- The test can see any order strictly below the first factorial with
index greater than n^(1/100)/4. The test itself may depend on n. -/
def SmallOrders (n : ℕ) (P : ℕ → Prop) :=
  ∀ m, P m → ∀ k : ℕ, k.factorial ≤ m → 4*(k:ℝ)*symRate n ≤ 1

variable {P : ℕ → Prop}

lemma SmallOrders.quarter (g : SmallOrders n P)
    (hd : trialMean d n p ≤ 99/100*L n) {m k : ℕ} (hm : P m) (hk : k.factorial ≤ m) :
    4*(k:ℝ) ≤ isoTarget d n p :=
  le_of_mul_le_mul_right ((g m hm k hk).trans (small_isoTarget hd)) (symRate_pos n)

lemma SmallOrders.poisson (g : SmallOrders n P)
    (hd : trialMean d n p ≤ 99/100*L n) :
    poissonEvent (isoTarget d n p) (fun k => P k.factorial) ≤ 4*symRate n := by
  have a := isoTarget_pos d n p
  have h := poisson_quarter a.le (P:=fun k => P k.factorial)
    (fun k hk => g.quarter hd hk le_rfl)
  apply (h.trans (exp_neg_bound (by positivity))).trans
  rw [div_le_iff₀ (by positivity)]
  linarith only [small_isoTarget hd]

lemma RateRange.small_orders (h : RateRange d n p) (g : SmallOrders n P)
    (hd : trialMean d n p ≤ 99/100*L n) :
    law d n p (fun R => P (autCount R)) ≤ 40*symRate n := by
  have a := isoTarget_pos d n p
  have b := small_isoTarget hd
  have r := symRate_pos n
  have c := h.mean_bounds.1
  have hm : 0 < meanIso d n p := by linarith
  have e : (meanIso d n p)⁻¹ ≤ 2*symRate n := by
    rw [← one_div,div_le_iff₀ hm]
    linarith only [b,mul_le_mul_of_nonneg_right c r.le]
  apply (small_count_bound d h.valid _ hm ?_).trans
  · have v := correction_inverse (show p ∈ Set.Icc (0:ℝ) (1/2) from ⟨h.valid.1.le,h.p_small.2⟩)
    linarith only [v,e,h.p_small.1,sym_rate_four h.large]
  intro u hu
  rw [count_cast,← iso_num_net]
  linarith only [c,g.quarter hd hu (autCount_lower (net d u))]

end RT
