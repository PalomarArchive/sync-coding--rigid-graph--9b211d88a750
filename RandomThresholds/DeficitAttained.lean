module

public import RandomThresholds.OrderPeak

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {k : ℕ}

def orderPeakParam (d : Bool) (k n : ℕ) :=
  if 0 < K n-log k ∧ K n-log k < (b d:ℝ)*n then
    (K n-log k)/((b d:ℝ)*n) else 1/2

lemma orderPeak_valid (d : Bool) (k : ℕ) : Valid (orderPeakParam d k) := by
  intro n
  unfold orderPeakParam
  split
  · rename_i h
    exact ⟨div_pos h.1 (h.1.trans h.2),(div_lt_one (h.1.trans h.2)).mpr h.2⟩
  · norm_num

lemma orderPeak_shift (d : Bool) (hk : 2 ≤ k) :
    ∀ᶠ n in atTop, trialMean d n (orderPeakParam d k n) - K n = -log k := by
  filter_upwards [rate_order_eventual,log_top.eventually (eventually_gt_atTop (log k))]
    with n o e
  have a : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h : 0 < K n-log k ∧ K n-log k < (b d:ℝ)*n := by
    constructor
    · linarith only [e,o.L_le_K]
    · linarith only [o.big,o.bulk,o.loggap,log_nonneg a,o.pos,
        mul_le_mul_of_nonneg_right (b_range d).1 o.hn.le]
  rw [trialMean,orderPeakParam,ite_eq_left h,mul_div_cancel₀ _ (h.1.trans h.2).ne']
  ring

theorem factorial_peak_attained (d : Bool) (hk : 2 ≤ k) :
    Tendsto (fun n => L n^k * orderDeficit d n (orderPeakParam d k n) (· = k.factorial))
      atTop (𝓝 (poissonMass k k)) := by
  apply (factorial_peak_iff (orderPeak_valid d k) hk d).mpr
  exact tendsto_const_nhds.congr' ((orderPeak_shift d hk).mono fun _ e => e.symm)

theorem sharp_factorial_deficit (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ d : Bool,
      (∀ p ∈ Set.Ioo (0:ℝ) 1,
        |L n^k * orderDeficit d n p (· = k.factorial)| < poissonMass k k + ε) ∧
      poissonMass k k - ε < L n^k * orderDeficit d n (orderPeakParam d k n) (· = k.factorial) := by
  have b := sub_lt_self (poissonMass k k) he
  filter_upwards [uniform_order_upper hk he,smallOrders_eventual (P:=(· = k.factorial))
    (m:=k.factorial) (fun _ e => e.le),
    (factorial_peak_attained true hk).eventually (lt_mem_nhds b),
    (factorial_peak_attained false hk).eventually (lt_mem_nhds b)] with n a g u v d
  exact ⟨fun p hp => a p hp d _ g (FirstFactorial.point hk),by cases d <;> assumption⟩

end RT
