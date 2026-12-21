module

public import RandomThresholds.UniformTable

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

/-- Poisson mass of the event P restricted to 0,…,m−1. -/
def poissonCut (m : ℕ) (P : ℕ → Prop) (a : ℝ) :=
  ∑ k ∈ range m, ind (P k) * poissonMass a k

lemma poissonCut_bounds (m : ℕ) (P : ℕ → Prop) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ poissonCut m P a ∧ poissonCut m P a ≤ 1 := by
  constructor
  · apply sum_nonneg
    intro k _
    unfold ind poissonMass
    split <;> positivity
  · calc
      _ ≤ exp (-a) * ∑ k ∈ range m, a^k / k.factorial := by
        rw [mul_sum]
        apply sum_le_sum
        intro k _
        unfold ind poissonMass
        split
        · rw [one_mul]
        · rw [zero_mul]
          positivity
      _ ≤ exp (-a) * exp a := by gcongr; exact sum_le_exp_of_nonneg ha m
      _ = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]

lemma poissonMass_succ_deriv (k : ℕ) (a : ℝ) :
    HasDerivAt (fun x => poissonMass x (k+1)) (poissonMass a k - poissonMass a (k+1)) a := by
  have h := hasDerivAt_id' a
  have g := h.neg.exp.mul ((h.fun_pow (k+1)).div_const ((k+1).factorial:ℝ))
  convert g using 1
  · rfl
  unfold poissonMass
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Pi.neg_apply]
  field_simp
  ring

lemma poissonCut_succ (m : ℕ) (P : ℕ → Prop) (a : ℝ) :
    poissonCut (m+1) P a = poissonCut m P a + ind (P m) * poissonMass a m :=
  sum_range_succ _ _

lemma poissonCut_deriv (m : ℕ) (P : ℕ → Prop) (a : ℝ) :
    HasDerivAt (poissonCut m P)
      (poissonCut (m-1) (fun k => P (k+1)) a - poissonCut m P a) a := by
  cases m with
  | zero => unfold poissonCut; simp [hasDerivAt_const]
  | succ m =>
    induction m with
    | zero =>
      have g := (hasDerivAt_id' a).neg.exp.const_mul (ind (P 0))
      unfold poissonCut
      simpa [poissonMass] using g
    | succ m ih =>
      have g := ih.add ((poissonMass_succ_deriv m a).const_mul (ind (P (m+1))))
      simp only [Nat.add_sub_cancel] at g ⊢
      rw [show poissonCut (m+1+1) P =
        fun x => poissonCut (m+1) P x + ind (P (m+1))*poissonMass x (m+1) by
          funext x; exact poissonCut_succ _ _ _]
      rw [poissonCut_succ m (fun k => P (k+1))]
      convert g using 1
      ring
end RT
