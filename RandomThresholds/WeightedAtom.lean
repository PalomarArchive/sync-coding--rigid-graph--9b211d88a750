module

public import RandomThresholds.PoissonFirst

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {D : ℝ}

def weightedAtom (n k : ℕ) (D : ℝ) :=
  transition n D 1 * (exp (-(D-K n))^k/k.factorial)

lemma RateOrder.weighted_late (o : RateOrder n) (k : ℕ) (g : 99/100*L n ≤ D) :
    |weightedAtom n k D-atomProfile k (D-K n)| ≤ atomConstant k*slowRate n := by
  rw [weightedAtom,transition,ite_eq_right (not_lt.mpr g)]
  let t := exp (-(D-K n))
  let v := (D+1)*exp (-(D-L n))
  have s := o.slow_pos
  have a : 0 < t := exp_pos _
  have b : t/2 ≤ v := by
    unfold t v
    rw [← o.t_scale,mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    linarith only [g,o.pos]
  have e : |v-t| ≤ slowRate n*(t^2+2*t+1) := o.damping_gap (δ:=1) ⟨zero_le_one,le_rfl⟩ D
  have w := (exp_negative_diff v t).trans (mul_le_mul e
    (exp_le_exp.mpr (neg_le_neg (le_min b (by linarith : t/2 ≤ t)))) (exp_pos _).le (by positivity))

  change |exp (-v)*(t^k/k.factorial)-exp (-t)*(t^k/k.factorial)| ≤ _
  rw [← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^k/k.factorial)]
  have u := mul_le_mul (atom_damped k a.le) (damped_poly a.le) (by positivity) (by positivity)
  rw [mul_mul_mul_comm,← exp_add,show -(t/4)+ -(t/4)= -(t/2) by ring] at u
  apply (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ t^k/k.factorial)).trans
  unfold atomConstant
  linarith only [mul_le_mul_of_nonneg_right u s.le,mul_nonneg
    (by positivity : (0:ℝ) ≤ (k:ℝ)+1) s.le]

lemma RateOrder.weighted_atom (o : RateOrder n) (k : ℕ) (D : ℝ) :
    |weightedAtom n k D-atomProfile k (D-K n)| ≤ atomConstant k*slowRate n := by
  rcases lt_or_ge D (99/100*L n) with g|g
  case inr => exact o.weighted_late k g
  rw [weightedAtom,transition,ite_eq_left g,zero_mul,zero_sub,abs_neg,abs_of_pos (atomProfile_pos _ _)]
  have e := o.early_intensity g.le
  have u : 1 ≤ exp (-(D-K n))*symRate n := by
    rw [← o.t_scale]
    linarith only [mul_le_mul_of_nonneg_left e o.pos.le,o.large]
  have v := atomProfile_pos k (D-K n)
  apply le_trans _ (mul_le_mul (atomConstant_large k) o.sym_le (symRate_pos n).le
    (le_trans (by positivity) (atomConstant_large k)))
  linarith only [mul_le_mul_of_nonneg_right u v.le,
    mul_le_mul_of_nonneg_right (atomProfile_tail k (D-K n)) (symRate_pos n).le]

end RT

