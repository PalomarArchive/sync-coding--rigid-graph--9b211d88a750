module

public import RandomThresholds.ShortUnion

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}


def correctionCost (C : ℝ) := 3100000 + 144*cap C^2
def signedCost (C : ℝ) := correctionCost C + (1+8*cap C)*(90*cap C^2)
def graphCost (C : ℝ) := signedCost C + 8*cap C

lemma signedCost_pos (C : ℝ) : 0 < signedCost C := by
  have := cap_pos C
  unfold signedCost correctionCost
  positivity

lemma graphCost_pos (C : ℝ) : 0 < graphCost C :=
  add_pos (signedCost_pos _) (by have := cap_pos C;positivity)

lemma length_range (sq : Bool) : 3 ≤ length sq ∧ length sq ≤ 4 := by cases sq <;> decide

lemma theta_nonneg (sq : Bool) (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) : 0 ≤ theta sq n p := by
  cases sq
  · exact leafMean_nonneg _ _ hp
  change 0 ≤ lowMean false n p
  rw [lowMean_eq]
  exact add_nonneg (meanIso_nonneg _ _ hp) (leafMean_nonneg _ _ hp)

lemma exp_bound {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hx)

lemma Window.nu_cap (h : Window n C w p) (sq : Bool) : nu sq n p ≤ 8*cap C := by
  have := h.big.size
  have := length_range sq
  have := cap_pos C
  exact (h.nu_le sq).trans (mul_le_of_le_one_right (by positivity)
    ((div_le_one (by positivity)).mpr (scales h.big (by omega))))

lemma Window.joint_small (h : Window n C w p) (sq : Bool) :
    |jointSum sq n p - nu sq n p * prob (edges false n) p (Test sq)| ≤
      144*cap C^2/n := by
  have := h.big.size
  have := h.big.positive
  have := cap_pos C
  have u := length_range sq
  apply (h.joint_bound sq).trans
  apply (mul_le_mul_of_nonneg_right (h.nu_le sq) (by positivity)).trans
  field_simp
  have b := scales h.big (j:=length sq) (by omega)
  rw [show L n ^ length sq = L n ^ (length sq-1) * L n by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at b
  linarith only [b]

/-- With the exact degree test the residual is already O(1/n). -/
theorem Window.corrected_test (h : Window n C w p) (sq : Bool) :
    |law false n (if sq then p else 1-p) Core -
      prob (edges false n) p (Test sq)*(1-nu sq n p)| ≤ correctionCost C/n := by
  have := h.big.size
  have a := abs_le.mp (h.joint_small sq)
  have b := abs_le.mp (h.union_diff sq)
  have c := h.remainder sq
  have d := (prob_bounds (edges false n) _ h.unit (Remainder sq)).1
  have e := decomposition (by omega : 3 ≤ n) sq p
  rw [correctionCost,add_div]
  have g : (3100000:ℝ)/n ≥ 3096576/n+2309/n := by rw [← add_div];gcongr;norm_num
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c,d,e,g]

/-- Signed triangle and square corrections, with the exact witness means. -/
theorem Window.signed (h : Window n C w p) (sq : Bool) :
    |law false n (if sq then p else 1-p) Core -
      exp (-theta sq n p)*(1-nu sq n p)| ≤ signedCost C*(L n/n) := by
  have := h.big.positive
  have := cap_pos C
  apply (abs_sub_le _ (prob (edges false n) p (Test sq)*(1-nu sq n p)) _).trans
  rw [signedCost,add_mul,← sub_mul,abs_mul]
  apply add_le_add
  · apply (h.corrected_test sq).trans
    rw [← mul_div_assoc]
    gcongr
    exact le_mul_of_one_le_right (by unfold correctionCost; positivity) (by linarith [h.big.high])
  rw [mul_assoc (1+8*cap C),mul_comm (1+8*cap C)]
  have e : |1-nu sq n p| ≤ 1+8*cap C := by
    apply (abs_sub _ _).trans
    rw [abs_one,abs_of_nonneg (nu_nonneg _ _ h.unit)]
    exact add_le_add le_rfl (h.nu_cap sq)
  exact mul_le_mul (h.test sq) e (abs_nonneg _) (by positivity)

theorem Window.graph (h : Window n C w p) (sq : Bool) :
    |law false n (if sq then p else 1-p) Core - exp (-theta sq n p)| ≤
      graphCost C*(L n^(length sq-1)/n) := by
  have := h.big.positive
  have := signedCost_pos C
  have r := length_range sq
  apply (abs_sub_le _ (exp (-theta sq n p)*(1-nu sq n p)) _).trans
  rw [graphCost,add_mul]
  apply add_le_add
  · apply (h.signed sq).trans
    have v : L n ≤ L n^(length sq-1) := by
      simpa using pow_le_pow_right₀ (by linarith [h.big.high] : 1 ≤ L n)
        (show 1 ≤ length sq-1 by omega)
    gcongr
  rw [mul_one_sub,sub_right_comm,sub_self,zero_sub,abs_neg,
    abs_of_nonneg (mul_nonneg (exp_pos _).le (nu_nonneg _ _ h.unit))]
  exact (mul_le_of_le_one_left (nu_nonneg _ _ h.unit)
    (exp_bound (theta_nonneg sq n h.unit))).trans (h.nu_le sq)

/-- Signed error bounds for a graph and its complement in the logarithmic window. -/
theorem signed_graph_window (C : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ w : ℝ, |w| ≤ C →
    |law false n (rate n w) Core -
      exp (-lowMean false n (rate n w))*(1-nu true n (rate n w))| ≤ signedCost C*(L n/n) ∧
    |law false n (1-rate n w) Core -
      exp (-leafMean false n (rate n w))*(1-nu false n (rate n w))| ≤ signedCost C*(L n/n) := by
  filter_upwards [windows C] with n v w hw
  exact ⟨(v w hw).1.signed true,(v w hw).1.signed false⟩

end RT.Short
