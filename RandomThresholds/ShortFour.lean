module

public import RandomThresholds.ShortDirected

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}


def directedCost (C : ℝ) := graphCost C + (90*cap C^2+cap C) + 2*cap C*√(cap C)

lemma graph_le_directed (C : ℝ) : graphCost C ≤ directedCost C := by
  have := cap_pos C
  unfold directedCost
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

lemma directedCost_pos (C : ℝ) : 0 < directedCost C :=
  (graphCost_pos C).trans_le (graph_le_directed C)

lemma directed (h : Window n C w p) (s : Window n C w (2*(p/2)-(p/2)^2)) :
    |law true n (p/2) Core - exp (-lowMean false n (2*(p/2)-(p/2)^2))| ≤
      directedCost C*(1/√((n:ℝ)*L n)) := by
  have := h.big.size
  have := h.big.positive
  have := cap_pos C
  have := graphCost_pos C
  have k := half_valid h
  have a := (twoPlus_error true (by omega : 2 ≤ n) k).trans (directed_star h s)
  have g : 0 ≤ lowMean true n (p/2) := by
    rw [lowMean_eq]
    exact add_nonneg (meanIso_nonneg _ _ k) (leafMean_nonneg _ _ k)
  have e := (exp_lip g (show 0 ≤ lowMean false n (2*(p/2)-(p/2)^2) from
    theta_nonneg true n s.unit)).trans (directed_mean h s)
  have b : |law false n (2*(p/2)-(p/2)^2) Core - exp (-lowMean false n (2*(p/2)-(p/2)^2))| ≤
      graphCost C*(L n^3/n) := s.graph true
  have r := scale_sqrt h.big
  have v : L n/n ≤ 1/√((n:ℝ)*L n) := by
    apply le_trans _ r
    exact div_le_div_of_nonneg_right (by
      simpa using pow_le_pow_right₀ (by linarith [h.big.high] : 1 ≤ L n) (by decide : 1 ≤ 3))
      (by positivity)
  rw [abs_le]
  constructor
  · have y := (abs_le.mp b).1
    have z := (mul_le_mul_of_nonneg_left r (graphCost_pos C).le).trans
      (mul_le_mul_of_nonneg_right (graph_le_directed C) (by positivity))
    linarith only [y,z,(core_transfer n k).1]
  have j := digraph_upper_finite n k
  have i := rare_bound h s
  have z := mul_le_mul_of_nonneg_left v (show 0 ≤ 90*cap C^2+cap C by positivity)
  have t : 0 ≤ graphCost C*(1/√((n:ℝ)*L n)) := by positivity
  unfold directedCost
  linarith only [j,i,(abs_le.mp a).2,(abs_le.mp e).2,z,t]

lemma Window.drop (h : Window n C w p) :
    |exp (-lowMean false n p)-exp (-leafMean false n p)| ≤ cap C/L n := by
  have a := meanIso_nonneg false n h.unit
  have b := leafMean_nonneg false n h.unit
  rw [lowMean_eq]
  apply (exp_lip (add_nonneg a b) b).trans
  rw [add_sub_cancel_right,abs_of_nonneg a]
  simpa [meanIso,isoProb,RT.b] using h.iso (j:=1) (by decide)

lemma sqrt_to_square (h : LargeSize n) :
    1/√((n:ℝ)*L n) ≤ 1/L n^2 := by
  have := h.positive
  apply one_div_le_one_div_of_le (by positivity)
  apply Real.le_sqrt_of_sq_le
  linarith only [mul_le_mul_of_nonneg_right (scales h (j:=3) (by decide)) h.positive.le]

lemma compact_bound {a b : ℝ} (hw : w ∈ Set.Icc a b) : |w| ≤ |a|+|b| := by
  rw [abs_le]
  constructor <;> linarith [hw.1,hw.2,neg_le_abs a,le_abs_self b,abs_nonneg b,abs_nonneg a]

def FourBounds (n : ℕ) (C w : ℝ) : Prop :=
  |law false n (rate n w) Core - exp (-lowMean false n (rate n w))| ≤
    graphCost C*(L n^3/n) ∧
  |law true n (rate n w/2) Core - exp (-lowMean false n (shadow n w))| ≤
    directedCost C*(1/√((n:ℝ)*L n)) ∧
  |law false n (1-rate n w) Core - exp (-leafMean false n (rate n w))| ≤
    graphCost C*(L n^2/n) ∧
  |law false n (rate n w) Core - exp (-leafMean false n (rate n w))| ≤
    (directedCost C+cap C)/L n ∧
  |law true n (rate n w/2) Core - exp (-leafMean false n (shadow n w))| ≤
    (directedCost C+cap C)/L n

lemma four (h : Window n C w (rate n w)) (s : Window n C w (shadow n w)) :
    FourBounds n C w := by
  have g : |law false n (rate n w) Core - exp (-lowMean false n (rate n w))| ≤
      graphCost C*(L n^3/n) := h.graph true
  have d := directed h s
  have := h.big.positive
  have f := (scale_sqrt h.big).trans (sqrt_to_square h.big)
  have i : 1/L n^2 ≤ 1/L n := one_div_le_one_div_of_le h.big.positive (by nlinarith [h.big.high])
  have e := (sqrt_to_square h.big).trans i
  have := graphCost_pos C
  have := directedCost_pos C
  refine ⟨g,d,h.graph false,?_,?_⟩
  · apply (abs_sub_le _ (exp (-lowMean false n (rate n w))) _).trans
    rw [add_div,div_eq_mul_one_div (directedCost C)]
    exact add_le_add (g.trans (mul_le_mul (graph_le_directed _) (f.trans i)
      (by positivity) (directedCost_pos C).le)) h.drop
  apply (abs_sub_le _ (exp (-lowMean false n (shadow n w))) _).trans
  rw [add_div,div_eq_mul_one_div (directedCost C)]
  exact add_le_add (d.trans (mul_le_mul_of_nonneg_left e (directedCost_pos _).le)) s.drop

/-- The four quantitative estimates of Theorem 4.1, including the two
versions which omit the isolate mean. -/
theorem four_windows (a b B : ℝ) : ∀ᶠ n : ℕ in atTop,
    (∀ w ∈ Set.Icc a b, FourBounds n (|a|+|b|) w) ∧
    (∀ c ∈ Set.Icc (0:ℝ) B, |law true n (1-c/n) Core-Dcore c| ≤ 27708/n) := by
  filter_upwards [windows (|a|+|b|),dense_directed B] with n g d
  exact ⟨fun _ h => four (g _ (compact_bound h)).1 (g _ (compact_bound h)).2,d⟩

end RT.Short
