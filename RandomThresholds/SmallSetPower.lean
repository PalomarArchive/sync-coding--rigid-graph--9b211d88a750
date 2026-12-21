module

public import RandomThresholds.GeometricSplit

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {U : Finset (Fin n)}

lemma RateOrder.small_entropy (o : RateOrder n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hg : Band n p) (h : (U.card:ℝ) ≤ L n) :
    exp 1 ^ 3 * (n * U.card * p^2) ≤ symRate n/2 := by
  have l := o.pos
  have g := pow_le_pow_left₀ (mul_nonneg o.hn.le hp.1) hg.2 2
  have y : (n:ℝ)*U.card*p^2 ≤ L n^9*(1/(n:ℝ)) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ o.hn]
    have v := mul_le_mul h g (sq_nonneg _) l.le
    linarith only [v]
  have a := pow_le_pow_left₀ (by have := symRate_pos n; positivity)
    (o.pow (by decide : 3 ≤ 8)) 3
  have t := symRate_pos n
  have b : L n^9*(1/(n:ℝ)) ≤ symRate n^3 := by
    linarith only [mul_le_mul_of_nonneg_left o.six (pow_nonneg l.le 9),
      mul_le_mul_of_nonneg_right a (pow_nonneg t.le 3)]
  have e := pow_le_pow_left₀ (exp_pos _).le (show exp 1 ≤ 3 by linarith [exp_one_certificate.2]) 3
  apply (mul_le_mul e (y.trans b) (by positivity) (by norm_num)).trans
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t.le (symRate_small o.large) 2) t.le,t]

lemma RateOrder.small_dense_base (o : RateOrder n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hg : Band n p) (h : 0 < U.card) (hw : (U.card:ℝ) ≤ L n) :
    exp 1*n/U.card * (exp 1*(inside U).card / (2*(U.card:ℝ))*p)^2 ≤ symRate n/2 := by
  have a : (0:ℝ)<U.card := by exact_mod_cast h
  have e : exp 1 * (inside U).card / (2*(U.card:ℝ)) * p ≤ exp 1 * U.card*p := by
    apply mul_le_mul_of_nonneg_right _ hp.1
    rw [div_le_iff₀ (by positivity),inside_size]
    linarith only [mul_nonneg (exp_pos 1).le a.le,mul_nonneg (exp_pos 1).le (sq_nonneg (U.card:ℝ))]
  have := hp.1
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 2)
    (by positivity : 0 ≤ exp 1*n/U.card)).trans
  apply le_trans _ (o.small_entropy hp hg hw)
  exact le_of_eq (by field_simp)

lemma RateOrder.small_dense_sets (o : RateOrder n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hg : Band n p) (h : 0 < U.card) (hw : (U.card:ℝ) ≤ L n) :
    (n.choose U.card:ℝ) * prob (edges false n) p
      (fun u => 2*U.card ≤ (u ∩ inside U).card) ≤ symRate n*(1/2:ℝ)^U.card := by
  have a := (many_keys hp (inside_sub U) (2*U.card)).trans
    (choose_scaled (by omega) hp.1)
  rw [Nat.cast_mul,Nat.cast_ofNat,pow_mul] at a
  apply (mul_le_mul (choose_exp n U.card h) a (prob_bounds _ _ hp _).1 (by positivity)).trans
  rw [← mul_pow]
  exact geo_small o h (by positivity) (o.small_dense_base hp hg h hw)

theorem RateOrder.thin_power (o : RateOrder n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hg : Band n p) (hr : tinyRate n ≤ 1/4) :
    prob (edges false n) p (fun u => ¬ThinSets u) ≤ symRate n := by
  apply geo_profile hp _ (fun U u => Tiny U ∧ 2*U.card ≤ (u ∩ inside U).card)
  · intro u _ hu
    unfold ThinSets at hu
    push Not at hu
    exact hu
  intro U hu
  rcases le_total (U.card:ℝ) (L n) with h|h
  · apply le_trans _ (o.small_dense_sets hp hg hu h)
    exact mul_le_mul_of_nonneg_left (prob_mono _ _ hp fun _ _ v => v.2) (by positivity)
  · exact (tiny_fixed (by have := o.order2; omega) o.pos hp hg hu).trans
      (geo_large o h (by rw [tinyRate];positivity) hr)

end RT
