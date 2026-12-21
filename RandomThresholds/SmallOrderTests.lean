module

public import RandomThresholds.DirectedOrders

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {P : ℕ → Prop} {k m : ℕ}

lemma smallOrders_of_bound (h : ∀ i, P i → i ≤ m)
    (e : 4*(m:ℝ)*symRate n ≤ 1) : SmallOrders n P := by
  intro i a j b
  have t : j ≤ m := (Nat.self_le_factorial j).trans (b.trans (h i a))
  have v : (j:ℝ) ≤ m := by exact_mod_cast t
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 4))
    (symRate_pos n).le).trans e

lemma smallOrders_eventual (h : ∀ i, P i → i ≤ m) : ∀ᶠ n in atTop, SmallOrders n P := by
  have t := symRate_zero.const_mul (4*(m:ℝ))
  rw [mul_zero] at t
  filter_upwards [t.eventually (ge_mem_nhds zero_lt_one)] with n g
  exact smallOrders_of_bound h g

lemma smallOrders_factorial (hk : 2 ≤ k) (h : ∀ i, P i → i ≤ k.factorial)
    (e : 4*(k:ℝ)*symRate n ≤ 1) : SmallOrders n P := by
  intro i a j b
  have t : j ≤ k := by
    by_contra! bad
    have u := Nat.factorial_lt_of_lt (by omega : 0 < k) bad
    exact u.not_ge (b.trans (h i a))
  have v : (j:ℝ) ≤ k := by exact_mod_cast t
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 4))
    (symRate_pos n).le).trans e

theorem directed_core_orders (hn : 1000000000000 ≤ L n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (g : SmallOrders n P) :
    |coreAutLaw true n p P - transition n (2*n*p) 1 * factorialLaw true n (1-p) P| ≤
      498*(n:ℝ)^(-(1/100:ℝ)) := by
  have h : LargeSize n := hn
  rw [← h.rate_identity]
  exact (h.endpoint.directed_mark hp g).trans_eq (by ring)

end RT
