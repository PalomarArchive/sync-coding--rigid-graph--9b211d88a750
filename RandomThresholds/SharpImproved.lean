module

public import RandomThresholds.JointBias

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

def improvedError (n : ℕ) :=
  sInf {ε : ℝ | ∀ p ∈ Set.Ioo (0:ℝ) 1, ImprovedTableWithin n p ε}

lemma PowerOrder.improved_upper (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    {ε : ℝ} (he : 2*exp (-2)+covCost n < L n^2*ε) :
    ImprovedTableWithin n p ε := by
  have h : 100*powerCost n < ε := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (L n))
    linarith only [o.cost_scaled,he,exp_pos (-2),mul_nonneg (sq_nonneg (L n)) (power_pos n).le]
  obtain ⟨a,b,c,d,_,e⟩ := o.table hp h
  refine ⟨a,b,c,d,?_,e⟩
  rw [abs_sub_comm]
  change |omittedBias n p| < ε
  rw [← mul_lt_mul_iff_right₀ (sq_pos_of_pos o.pos),← abs_of_nonneg (sq_nonneg (L n)),
    ← abs_mul,abs_of_nonneg (sq_nonneg (L n))]
  have a := (abs_abs_sub_abs_le _ _).trans (o.omitted_profile hp)
  rw [abs_of_pos (covProfile_pos _)] at a
  linarith only [(abs_le.mp a).2,he,(covProfile_maximum (n*(1-p)-K n)).1]

lemma PowerOrder.improved_lower (o : PowerOrder n) {ε : ℝ}
    (h : ∀ p ∈ Set.Ioo (0:ℝ) 1, ImprovedTableWithin n p ε) :
    2*exp (-2)-covCost n ≤ L n^2*ε := by
  obtain ⟨hp,_,eq⟩ := o.cov_param
  have a := (abs_le.mp (o.omitted_profile (flip_open hp))).1
  rw [sub_sub_cancel,eq,sub_right_comm,sub_self,zero_sub,covProfile_at_peak] at a
  have b := (h _ (flip_open hp)).2.2.2.2.1
  rw [abs_sub_comm] at b
  change |omittedBias n (1-covParam n)| < ε at b
  linarith only [a,mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt b) (sq_pos_of_pos o.pos)]

theorem sharp_improved_rate :
    Tendsto (fun n => L n^2*improvedError n) atTop (𝓝 (2*exp (-2))) := by
  apply tendsto_cov_sandwich
  filter_upwards [power_order_eventual] with n o
  exact o.sandwich_cost (S:={ε : ℝ | ∀ p ∈ Set.Ioo (0:ℝ) 1, ImprovedTableWithin n p ε})
    (fun _ h => o.improved_lower h) (fun _ h _ hp => o.improved_upper hp h)

end RT
