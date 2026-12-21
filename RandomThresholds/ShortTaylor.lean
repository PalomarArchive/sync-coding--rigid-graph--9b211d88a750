module

public import RandomThresholds.ShortMean

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}


def second (n : ℕ) := log (L n)/L n
def linear (sq : Bool) (n : ℕ) (w : ℝ) :=
  F w*(1-exp (-w)*shiftTerm sq n w)

def taylorCost (C : ℝ) := directedCost C + 40*cap C + 9*cap C^2
def limitCost (C : ℝ) := taylorCost C + 3*cap C

lemma taylor_pos (C : ℝ) : 0 < taylorCost C := by
  have := directedCost_pos C
  have := cap_pos C
  unfold taylorCost
  positivity

lemma second_range (h : LargeSize n) :
    0 < second n ∧ second n ≤ 1 ∧ 1/L n ≤ second n := by
  have := h.positive
  have a : 1 ≤ log (L n) := by linarith [h.ll]
  exact ⟨div_pos (by linarith) h.positive,(div_le_one h.positive).mpr (by linarith [h.ratio]),
    div_le_div_of_nonneg_right a h.positive.le⟩

lemma Window.offset (h : Window n C w p) (g : C ≤ log (L n)) (sq : Bool) :
    0 ≤ shiftTerm sq n w ∧ shiftTerm sq n w ≤ 3*second n := by
  have := h.big.positive
  have r := abs_le.mp h.bound
  unfold shiftTerm second
  rw [← mul_div_assoc]
  constructor
  · apply div_nonneg _ h.big.positive.le
    split <;> linarith [r.1]
  apply div_le_div_of_nonneg_right _ h.big.positive.le
  split <;> linarith [h.big.ll,r.2]

lemma exp_taylor {x : ℝ} (h : 0 ≤ x) : |exp (-x)-(1-x)| ≤ x^2 := by
  have a := mul_le_mul_of_nonneg_right (add_one_le_exp x) (exp_pos (-x)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at a
  have i := add_one_le_exp (-x)
  rw [abs_of_nonneg (by linarith : 0 ≤ exp (-x)-(1-x))]
  linarith only [a,mul_le_mul_of_nonneg_left i h]

lemma model_linear {x : ℝ} (g : 0 ≤ x) :
    |exp (-(exp (-w)*(1+x))) - F w*(1-exp (-w)*x)| ≤ (exp (-w)*x)^2 := by
  rw [show -(exp (-w)*(1+x)) = -exp (-w) + -(exp (-w)*x) by ring,exp_add,F,
    ← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (exp_bound (exp_pos _).le)).trans
    (exp_taylor (by positivity))

lemma Window.taylor (h : Window n C w p) (g : C ≤ log (L n)) (sq : Bool)
    {P : ℝ} (b : |P-exp (-theta sq n p)| ≤ directedCost C*(1/√((n:ℝ)*L n))) :
    |P-linear sq n w| ≤ taylorCost C*second n^2 := by
  have a := h.offset g sq
  have r := second_range h.big
  have hl := h.big.positive
  have hn := h.big.size
  have := cap_pos C
  have d : 1/L n^2 ≤ second n^2 := by
    simpa only [div_pow,one_pow] using pow_le_pow_left₀ (by positivity) r.2.2 2
  have m : L n^2/n ≤ second n^2 := by
    apply le_trans _ d
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    exact scales h.big (by decide)
  have e := (exp_lip (theta_nonneg sq n h.unit)
    (mul_nonneg (exp_pos _).le (by linarith [a.1] : 0 ≤ 1+shiftTerm sq n w))).trans (h.mean sq)
  apply (abs_sub_le _ (exp (-theta sq n p)) _).trans
  apply (add_le_add b ((abs_sub_le _ _ _).trans (add_le_add e (model_linear a.1)))).trans
  have i := pow_le_pow_left₀ (mul_nonneg (exp_pos _).le a.1)
    (mul_le_mul h.shift_bound a.2 a.1 (cap_pos _).le) 2
  unfold taylorCost
  linarith only [i,mul_le_mul_of_nonneg_left m (cap_pos C).le,
    mul_le_mul_of_nonneg_left ((sqrt_to_square h.big).trans d) (directedCost_pos C).le]

def Expansion (sq : Bool) (n : ℕ) (C w P : ℝ) :=
  |P-linear sq n w| ≤ taylorCost C*second n^2 ∧ |P-F w| ≤ limitCost C*second n

lemma Window.expand (h : Window n C w p) (g : C ≤ log (L n)) (sq : Bool)
    {P : ℝ} (b : |P-exp (-theta sq n p)| ≤ directedCost C*(1/√((n:ℝ)*L n))) :
    Expansion sq n C w P := by
  have a := h.offset g sq
  have r := second_range h.big
  have e := h.taylor g sq b
  refine ⟨e,(abs_sub_le _ (linear sq n w) _).trans ?_⟩
  rw [limitCost,add_mul]
  apply add_le_add
  · exact e.trans (mul_le_mul_of_nonneg_left (by nlinarith [r.1,r.2.1]) (taylor_pos _).le)
  have y := mul_nonneg (exp_pos (-w)).le a.1
  have t : 0 ≤ F w := (exp_pos _).le
  rw [linear,mul_one_sub,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg t y)]
  apply (mul_le_of_le_one_left y (exp_bound (exp_pos _).le)).trans
  exact (mul_le_mul h.shift_bound a.2 a.1 (cap_pos _).le).trans_eq (by ring)

lemma Window.graph_sqrt (h : Window n C w p) (sq : Bool) :
    |law false n (if sq then p else 1-p) Core-exp (-theta sq n p)| ≤
      directedCost C*(1/√((n:ℝ)*L n)) := by
  have := h.big.positive
  have g := length_range sq
  have e := pow_le_pow_right₀ (by linarith [h.big.high] : 1 ≤ L n)
    (show length sq-1 ≤ 3 by omega)
  exact (h.graph sq).trans (mul_le_mul (graph_le_directed _)
    ((div_le_div_of_nonneg_right e (by positivity)).trans (scale_sqrt h.big))
    (by positivity) (directedCost_pos _).le)

/-- Both orders for the three logarithmic windows. The first Taylor
coefficient includes the additional isolate term exactly in the sparse rows. -/
theorem taylor_windows (C : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ w : ℝ, |w| ≤ C →
    Expansion true n C w (law false n (rate n w) Core) ∧
    Expansion true n C w (law true n (rate n w/2) Core) ∧
    Expansion false n C w (law false n (1-rate n w) Core) := by
  filter_upwards [windows C,ll_top.eventually (eventually_ge_atTop C)] with n v g w hw
  obtain ⟨h,s⟩ := v w hw
  exact ⟨h.expand g true (h.graph_sqrt true),s.expand g true (directed h s),
    h.expand g false (h.graph_sqrt false)⟩
end RT.Short
