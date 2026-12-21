module

public import RandomThresholds.ShortSigned

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}


lemma shadow_eq (p : ℝ) : 1-(2*p-p^2) = (1-p)^2 := by ring

lemma low_double {m : ℕ} (hm : 1 ≤ m) (p : ℝ) :
    lowMass m (2*p-p^2) - lowMass (2*m) p =
      m*p^2*(1-(2*p-p^2))^(m-1) := by
  unfold lowMass oneMass
  rw [shadow_eq,pow_mul,show 2*m-1 = 2*(m-1)+1 by omega,pow_succ _ (2*(m-1)),pow_mul]
  push_cast
  ring

lemma exp_lip {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) : |exp (-x)-exp (-y)| ≤ |x-y| :=
  (exp_negative_diff x y).trans
    (mul_le_of_le_one_right (abs_nonneg _) (exp_bound (le_min a b)))

lemma half_valid (h : Window n C w p) : p/2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by linarith [h.unit.1],by linarith [h.unit.2]⟩

lemma directed_star (h : Window n C w p) (s : Window n C w (2*(p/2)-(p/2)^2)) :
    starCost true 1 n (p/2) ≤ 90*cap C^2*(L n/n) := by
  have := h.big.size
  have := h.big.positive
  have hp := half_valid h
  have i := sub_nonneg.mpr hp.2
  have j := hp.1
  have u := sub_nonneg.mpr s.unit.2
  have c : 0 ≤ lowMass (2*(n-2)) (p/2) := by unfold lowMass oneMass;positivity
  have m := low_double (m:=n-2) (by omega) (p/2)
  have r : lowMass (2*(n-2)) (p/2) ≤ lowMass (n-2) (2*(p/2)-(p/2)^2) := by
    rw [← sub_nonneg,m]
    positivity
  simp only [starCost,extMass,cutoffMass,show b true = 2 from rfl,Nat.cast_ofNat,one_ne_zero,
    ite_false]
  calc
    _ ≤ 10*L n/n*(3*cap C)^2 := by
      gcongr ?_ * ?_ ^ 2
      · linarith [h.price]
      · exact (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg n)).trans (s.ext (by decide))
    _ = _ := by ring

lemma directed_mean (h : Window n C w p) (s : Window n C w (2*(p/2)-(p/2)^2)) :
    |lowMean true n (p/2) - lowMean false n (2*(p/2)-(p/2)^2)| ≤ cap C*(L n/n) := by
  have := h.big.size
  have := h.big.positive
  have := cap_pos C
  have := sub_nonneg.mpr s.unit.2
  have := h.unit.1
  rw [abs_sub_comm,lowMean,lowMean,show b false = 1 from rfl,one_mul,
    show b true = 2 from rfl,← mul_sub,low_double (by omega),Nat.sub_sub,
    abs_of_nonneg (by positivity)]
  calc
    _ ≤ (n:ℝ)*(n*(p/2)^2*(cap C/(n*L n))) := by
      gcongr
      · exact Nat.sub_le _ _
      · exact s.power (by decide)
    _ = ((n:ℝ)*p/2)^2*(cap C/(n*L n)) := by ring
    _ ≤ L n^2*(cap C/(n*L n)) := by
      gcongr
      linarith [h.hi]
    _ = _ := by field_simp

lemma scale_sqrt (h : LargeSize n) :
    L n^3/n ≤ 1/√((n:ℝ)*L n) := by
  have := h.size
  have := h.positive
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (scales h (j:=7) (by decide)) (Nat.cast_nonneg (α:=ℝ) n)]

lemma rare_bound (h : Window n C w p) (s : Window n C w (2*(p/2)-(p/2)^2)) :
    prob (edges true n) (p/2) rareCore ≤ (2*cap C*√(cap C))*(1/√((n:ℝ)*L n)) := by
  have := h.big.size
  have := h.big.positive
  have := cap_pos C
  have := h.unit.1
  have e := sub_nonneg.mpr (half_valid h).2
  have a := s.power (j:=2) (by decide)
  rw [shadow_eq,← pow_mul, mul_comm 2 (n-2),pow_mul] at a
  have g : (1-p/2)^(n-2) ≤ √(cap C)/√((n:ℝ)*L n) := by
    rw [← Real.sqrt_div (cap_pos _).le]
    exact Real.le_sqrt_of_sq_le a
  apply (rare_core_bound (by omega) (half_valid h)).trans
  rw [mul_comm 3 (n-2),pow_mul,pow_succ _ 2]
  calc
    _ ≤ 2*(n:ℝ)*L n * (cap C/(n*L n)*(√(cap C)/√((n:ℝ)*L n))) := by
      apply mul_le_mul _ (mul_le_mul a g (by positivity) (by positivity))
        (by positivity) (by positivity)
      linarith only [mul_le_mul_of_nonneg_left h.hi (Nat.cast_nonneg (α:=ℝ) n)]
    _ = _ := by field_simp

end RT.Short
