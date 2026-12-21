module

public import RandomThresholds.ShortFour

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}


lemma Window.shift_bound (h : Window n C w p) : exp (-w) ≤ cap C :=
  exp_le_exp.mpr (by linarith [(abs_le.mp h.bound).1])

lemma Window.shift (h : Window n C w p) {j : ℕ} (hj : j ≤ 3) :
    |((n-j:ℕ):ℝ)*p-(K n+w)| ≤ 7*(L n^2/n) := by
  have := h.big.size
  have e : (j:ℝ) ≤ 3 := by exact_mod_cast hj
  have g : p ≤ 2*(L n^2/n) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [h.hi,h.big.high]
  have b := mul_le_mul e g h.unit.1 (by norm_num)
  rw [Nat.cast_sub (by omega),abs_le]
  constructor <;> linarith [(abs_le.mp h.near).1,(abs_le.mp h.near).2,
    mul_nonneg (Nat.cast_nonneg j) h.unit.1]

lemma Window.tail_error (h : Window n C w p) {j : ℕ} (hj : j ≤ 3) :
    |(n:ℝ)*(1-p)^(n-j)-exp (-w)/L n| ≤ 11*cap C*(L n/n) := by
  have hn := h.big.size
  have hl := h.big.positive
  have hp := h.unit.1
  have hc := cap_pos C
  have hx := sub_nonneg.mpr h.unit.2
  have d := unit_exp_diff (show 1-p ∈ Set.Icc (0:ℝ) 1 from ⟨hx,sub_le_self _ hp⟩)
  rw [sub_sub_cancel] at d
  have e := power_lip_factor hx (show 1-p ≤ exp (-p) by linarith [add_one_le_exp (-p)]) (n-j)
  rw [← exp_nat_mul,← exp_nat_mul,mul_neg,mul_neg,Nat.sub_sub] at e
  have a : |(1-p)^(n-j) - exp (-(((n-j:ℕ):ℝ)*p))| ≤
      ((n:ℝ)*p^2)*(cap C/(n*L n)) := by
    apply e.trans
    exact mul_le_mul (mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _)) d (abs_nonneg _)
      (by positivity)) (h.tail (by omega)) (exp_pos _).le (by positivity)
  have r : exp (-(K n+w)) = exp (-w)/(n*L n) := by
    rw [← exp_K (by omega),← exp_sub];congr 1;ring
  have v : exp (-(min (((n-j:ℕ):ℝ)*p) (K n+w))) ≤ cap C/(n*L n) := by
    rcases min_choice (((n-j:ℕ):ℝ)*p) (K n+w) with g|g <;> rw [g]
    · exact h.tail (by omega)
    rw [r]
    exact div_le_div_of_nonneg_right h.shift_bound (by positivity)
  have b := (exp_negative_diff _ _).trans
    (mul_le_mul (h.shift hj) v (exp_pos _).le (by positivity))
  have t : (n:ℝ)*p^2 ≤ 4*(L n^2/n) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by positivity) h.hi 2]
  rw [show exp (-w)/L n = (n:ℝ)*exp (-(K n+w)) by rw [r];field_simp,← mul_sub,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  apply (mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans
    (add_le_add (a.trans (mul_le_mul_of_nonneg_right t (by positivity))) b))
    (Nat.cast_nonneg (α:=ℝ) n)).trans
  exact le_of_eq (by field_simp;ring)

def shiftTerm (sq : Bool) (n : ℕ) (w : ℝ) :=
  (log (L n)+w+(if sq then 1 else 0))/L n

lemma Window.leaf (h : Window n C w p) :
    |leafMean false n p - exp (-w)*(1+shiftTerm false n w)| ≤ 29*cap C*(L n^2/n) := by
  have hn := h.big.size
  have hl := h.big.positive
  have hp := h.unit.1
  have hc := cap_pos C
  have a : leafMean false n p = ((n-1:ℕ):ℝ)*p*((n:ℝ)*(1-p)^(n-2)) := by
    rw [leafMean,show b false = 1 from rfl,one_mul,oneMass,Nat.sub_sub]
    ring
  have r : 0 ≤ ((n-1:ℕ):ℝ)*p := by positivity
  have v : ((n-1:ℕ):ℝ)*p ≤ 2*L n :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hp).trans h.hi
  have g : exp (-w)/L n ≤ cap C := (div_le_self (exp_pos _).le
    (by linarith [h.big.high])).trans h.shift_bound
  have y : exp (-w)*(1+shiftTerm false n w) = (K n+w)*(exp (-w)/L n) := by
    simp [shiftTerm,K];field_simp;ring
  rw [a,y]
  apply (abs_sub_le _ (((n-1:ℕ):ℝ)*p*(exp (-w)/L n)) _).trans
  rw [← mul_sub,← sub_mul,abs_mul,abs_of_nonneg r,abs_mul,
    abs_of_nonneg (show 0 ≤ exp (-w)/L n by positivity)]
  apply (add_le_add (mul_le_mul v (h.tail_error (by decide)) (abs_nonneg _) (by positivity))
    (mul_le_mul (h.shift (by decide)) g (by positivity) (by positivity))).trans
  exact le_of_eq (by ring)

lemma Window.mean (h : Window n C w p) (sq : Bool) :
    |theta sq n p-exp (-w)*(1+shiftTerm sq n w)| ≤ 40*cap C*(L n^2/n) := by
  have := h.big.positive
  have := cap_pos C
  cases sq
  · apply h.leaf.trans
    gcongr
    norm_num
  have a : meanIso false n p = (n:ℝ)*(1-p)^(n-1) := by simp [meanIso,isoProb,b]
  rw [theta,ite_eq_left rfl,lowMean_eq,a,show exp (-w)*(1+shiftTerm true n w) =
    exp (-w)/L n + exp (-w)*(1+shiftTerm false n w) by simp [shiftTerm];ring,
    add_sub_add_comm]
  apply (abs_add_le _ _).trans
  have l : L n/n ≤ L n^2/n := div_le_div_of_nonneg_right (by nlinarith [h.big.high]) (by positivity)
  linarith only [h.tail_error (j:=1) (by decide),h.leaf,mul_le_mul_of_nonneg_left l (cap_pos C).le]

end RT.Short
