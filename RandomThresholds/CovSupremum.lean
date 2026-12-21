module

public import RandomThresholds.CovPeak

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

def covParam (n : ℕ) := (K n-log 2)/n

lemma RateOrder.cov_param (o : RateOrder n) :
    covParam n ∈ Set.Ioo (0:ℝ) 1 ∧ covParam n < 1/2 ∧ n*covParam n = K n-log 2 := by
  have h : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have l := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have a : 0 < covParam n := div_pos (by linarith only [o.L_le_K,o.large,h]) o.hn
  have b : covParam n < 1/2 := by
    rw [covParam,div_lt_iff₀ o.hn]
    linarith only [o.big,o.bulk,o.loggap,o.large,l]
  exact ⟨⟨a,by linarith⟩,b,mul_div_cancel₀ _ o.hn.ne'⟩

lemma RateOrder.cov_witness (o : RateOrder n) (d : Bool) :
    ∃ p ∈ Set.Ioo (0:ℝ) 1, trialMean d n p-K n = -log 2 := by
  obtain ⟨a,b,c⟩ := o.cov_param
  cases d
  · exact ⟨_,a,by rw [trial_G,c];ring⟩
  · exact ⟨covParam n/2,⟨by linarith [a.1],by linarith⟩,by rw [trial_D];linarith only [c]⟩

def covError (d : Bool) (n : ℕ) :=
  sInf {ε : ℝ | ∀ p ∈ Set.Ioo (0:ℝ) 1, |asymCoreCov d n p| < ε}

lemma RateOrder.covCost_pos (o : RateOrder n) : 0 < covCost n := by
  have := power_pos n
  have := o.slow_pos
  unfold covCost
  positivity

lemma RateOrder.cost_scaled (o : RateOrder n) :
    232*(L n^2 * powerCost n) ≤ covCost n := by
  unfold covCost
  linarith only [o.slow_pos]

lemma RateOrder.sandwich_cost (o : RateOrder n) {S : Set ℝ}
    (h : ∀ ε ∈ S, 2*exp (-2)-covCost n ≤ L n^2*ε)
    (g : ∀ ε, 2*exp (-2)+covCost n < L n^2*ε → ε ∈ S) :
    L n^2*sInf S ∈ Set.Icc (2*exp (-2)-covCost n) (2*exp (-2)+2*covCost n) := by
  have l := sq_pos_of_pos o.pos
  have a : (2*exp (-2)+2*covCost n)/L n^2 ∈ S := by
    apply g
    rw [mul_div_cancel₀ _ l.ne']
    linarith only [o.covCost_pos]
  have b : (2*exp (-2)-covCost n)/L n^2 ∈ lowerBounds S := by
    intro ε he
    rw [div_le_iff₀ l,mul_comm _ (L n^2)]
    exact h ε he
  have u := csInf_le ⟨_,b⟩ a
  have v := le_csInf ⟨_,a⟩ b
  rw [le_div_iff₀ l,mul_comm] at u
  rw [div_le_iff₀ l,mul_comm _ (L n^2)] at v
  exact ⟨v,u⟩

lemma tendsto_cov_sandwich {f : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, f n ∈ Set.Icc (2*exp (-2)-covCost n) (2*exp (-2)+2*covCost n)) :
    Tendsto f atTop (𝓝 (2*exp (-2))) := by
  have a := (tendsto_const_nhds (x:=2*exp (-2))).sub covCost_zero
  have b := (tendsto_const_nhds (x:=2*exp (-2))).add (covCost_zero.const_mul 2)
  rw [sub_zero] at a
  rw [mul_zero,add_zero] at b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' a b
    (h.mono fun _ hn => hn.1) (h.mono fun _ hn => hn.2)

theorem sharp_covariance (d : Bool) :
    Tendsto (fun n => L n^2*covError d n) atTop (𝓝 (2*exp (-2))) := by
  apply tendsto_cov_sandwich
  filter_upwards [power_order_eventual] with n o
  apply o.sandwich_cost
  · intro ε he
    obtain ⟨p,hp,e⟩ := o.cov_witness d
    have b := (abs_le.mp (o.cov_profile hp d)).1
    rw [e,covProfile_at_peak] at b
    linarith only [b,mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt (he p hp)) (sq_pos_of_pos o.pos)]
  · intro ε he p hp
    rw [← mul_lt_mul_iff_right₀ (sq_pos_of_pos o.pos),← abs_of_nonneg (sq_nonneg (L n)),
      ← abs_mul,abs_of_nonneg (sq_nonneg (L n))]
    have a := (abs_abs_sub_abs_le _ _).trans (o.cov_profile hp d)
    rw [abs_of_pos (covProfile_pos _)] at a
    linarith only [(abs_le.mp a).2,he,(covProfile_maximum (trialMean d n p-K n)).1]

end RT
