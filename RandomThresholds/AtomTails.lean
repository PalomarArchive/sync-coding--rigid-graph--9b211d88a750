module

public import RandomThresholds.CoreAtomWindow

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

def atomProfile (k : ℕ) (x : ℝ) := poissonMass (exp (-x)) k

def atomConstant (k : ℕ) := (4:ℝ)^k*1000 + (k+1:ℝ)

lemma atomConstant_large (k : ℕ) : k+1 ≤ atomConstant k := by
  unfold atomConstant
  exact le_add_of_nonneg_left (by positivity)

lemma atomProfile_pos (k : ℕ) (x : ℝ) : 0 < atomProfile k x := by
  unfold atomProfile poissonMass
  positivity

lemma atom_damped (k : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    v^k/k.factorial*exp (-(v/4)) ≤ 4^k := by
  have g := pow_div_factorial_le_exp (v/4) (by positivity) k
  rw [div_pow,div_right_comm,div_le_iff₀ (by positivity : 0 < (4:ℝ)^k)] at g
  rwa [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm (4^k:ℝ)]

lemma atomProfile_tail (k : ℕ) (x : ℝ) :
    exp (-x)*atomProfile k x ≤ k+1 := by
  have g := pow_div_factorial_le_exp (exp (-x)) (exp_pos _).le (k+1)
  rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    div_le_iff₀ (by positivity : 0 < ((k:ℝ)+1)*k.factorial)] at g
  rw [atomProfile,poissonMass,exp_neg (exp (-x)),mul_left_comm,← div_eq_inv_mul,
    div_le_iff₀ (exp_pos _)]
  field_simp
  linarith only [g]

lemma damped_poly {v : ℝ} (hv : 0 ≤ v) :
    (v^2+2*v+1)*exp (-(v/4)) ≤ 1000 := by
  have g := pow_div_factorial_le_exp (v/4) (by positivity) 2
  norm_num [Nat.factorial] at g
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [g,add_one_le_exp (v/4),hv,exp_pos (v/4)]

end RT
