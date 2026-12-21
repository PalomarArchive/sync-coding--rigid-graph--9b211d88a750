module

public import RandomThresholds.OrderCovApprox

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {u : ℝ} {P : ℕ → Prop} {k : ℕ}

lemma poisson_shift_price (hu : 0 ≤ u) (k j : ℕ) :
    poissonMass u (k+j) ≤ u^k/k.factorial * poissonMass u j := by
  have q := Nat.le_of_dvd (Nat.factorial_pos (k+j))
    (Nat.factorial_mul_factorial_dvd_factorial_add k j)
  have a : (k.factorial:ℝ)*j.factorial ≤ (k+j).factorial := by exact_mod_cast q
  unfold poissonMass
  rw [pow_add]
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ u^k*u^j) (by positivity) a) (exp_pos (-u)).le).trans
  exact le_of_eq (by ring)

lemma poisson_first_upper (hu : 0 ≤ u) (b : ∀ i, P i → k ≤ i) :
    poissonEvent u P ≤ u^k/k.factorial := by
  have e := (poisson_total u).mul_left (u^k/k.factorial)
  rw [mul_one] at e
  apply le_of_tendsto_of_tendsto ((poissonCut_limit hu P).comp
    (tendsto_add_atTop_nat k)) e.tendsto_sum_nat
  apply Eventually.of_forall
  intro m
  change poissonCut (m+k) P u ≤ _
  rw [poissonCut,Nat.add_comm m k,sum_range_add]
  have z : ∑ i ∈ range k, ind (P i)*poissonMass u i = 0 := by
    apply sum_eq_zero
    intro i hi
    have v : ¬P i := fun h => (Nat.not_le_of_lt (mem_range.mp hi)) (b i h)
    simp [ind,v]
  rw [z,zero_add]
  apply sum_le_sum
  intro j _
  apply le_trans _ (poisson_shift_price hu k j)
  exact mul_le_of_le_one_left (by unfold poissonMass;positivity) (ind_unit _).2

lemma poisson_first_lower (hu : 0 ≤ u) (a : P k) : poissonMass u k ≤ poissonEvent u P := by
  apply ge_of_tendsto (poissonCut_limit hu P)
  filter_upwards [eventually_gt_atTop k] with m h
  unfold poissonCut
  have e := single_le_sum (f:=fun i => ind (P i)*poissonMass u i)
    (fun i _ => mul_nonneg (ind_unit _).1 (by unfold poissonMass; positivity)) (mem_range.mpr h)
  simpa [ind,a] using e

end RT
