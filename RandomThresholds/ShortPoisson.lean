module

public import RandomThresholds.ShortWindow

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}


lemma cap_pos (C : ℝ) : 0 < cap C := exp_pos _

lemma Window.price (h : Window n C w p) : 4*p + 2/n ≤ 10*L n/n := by
  have := h.big.size
  have i : (0:ℝ)<n := by positivity
  field_simp
  linarith [h.big.high,h.hi]

lemma Window.ext (h : Window n C w p) {j : ℕ} (hj : j ≤ 3) :
    n*lowMass (n-j) p ≤ 3*cap C := by
  have hn := h.big.size
  have hl := h.big.positive
  have hp := h.unit.1
  have t : ((n-j:ℕ):ℝ)*p ≤ 2*L n :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hp).trans h.hi
  have hx := sub_nonneg.mpr h.unit.2
  rw [lowMass,oneMass,Nat.sub_sub]
  calc
    _ ≤ (n:ℝ)*(cap C/(n*L n) + 2*L n*(cap C/(n*L n))) := by
      have := cap_pos C
      gcongr
      · exact h.power (by omega)
      · exact h.power (by omega)
    _ = (1/L n+2)*cap C := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
        linarith [(div_le_one hl).mpr (show 1 ≤ L n by linarith [h.big.high])]) (cap_pos C).le

lemma Window.iso (h : Window n C w p) {j : ℕ} (hj : j ≤ 4) :
    n*(1-p)^(n-j) ≤ cap C/L n := by
  have := h.big.size
  have := h.big.positive
  exact (mul_le_mul_of_nonneg_left (h.power hj) (Nat.cast_nonneg _)).trans_eq (by field_simp)

lemma Window.star (h : Window n C w p) :
    starCost false 1 n p ≤ 90*cap C^2*(L n/n) := by
  simp only [starCost,extMass,cutoffMass,b,Bool.false_eq_true,ite_false,Nat.cast_one,
    one_mul,mul_one,one_ne_zero]
  have := h.big.positive
  have := h.unit.1
  have := sub_nonneg.mpr h.unit.2
  calc
    _ ≤ 10*L n/n*(3*cap C)^2 := by
      have a : 0 ≤ lowMass (n-2) p := by unfold lowMass oneMass; positivity
      gcongr ?_ * ?_ ^ 2
      · exact h.price
      · exact h.ext (j:=2) (by decide)
    _ = _ := by ring

def PoissonBounds (n : ℕ) (C p : ℝ) : Prop :=
  (∀ P : ℕ → ℕ → Prop,
    |countPairLaw false n p P - poissonJoint (meanIso false n p) (leafMean false n p) P| ≤
      270*cap C^2*(L n/n)) ∧
  (∀ Q : ℕ → Prop,
    |law false n p (fun R => Q (NumIsolates R)) - poissonEvent (meanIso false n p) Q| ≤
      10*cap C^2/(n*L n))

theorem Window.poisson (h : Window n C w p) : PoissonBounds n C p := by
  have := h.big.size
  have := h.big.positive
  constructor
  · intro P
    exact (joint_count_tv false (by omega) h.unit P).trans
      (by linarith [h.star])
  · intro Q
    apply (isolate_tv false (by omega) h.unit Q).trans
    simp only [starCost,extMass,cutoffMass,b,Bool.false_eq_true,ite_false,ite_true,Nat.cast_one,
      one_mul,mul_one]
    have := sub_nonneg.mpr h.unit.2
    calc
      _ ≤ 10*L n/n*(cap C/L n)^2 := by
        gcongr
        · exact h.price
        · exact h.iso (by decide)
      _ = _ := by field_simp

/-- Theorem 4.2. Both total variation estimates hold for every test at once. -/
theorem poisson_window (C : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ w : ℝ, |w| ≤ C →
    PoissonBounds n C (rate n w) ∧ PoissonBounds n C (shadow n w) := by
  filter_upwards [windows C] with n h w hw
  exact ⟨(h w hw).1.poisson,(h w hw).2.poisson⟩

end RT.Short
