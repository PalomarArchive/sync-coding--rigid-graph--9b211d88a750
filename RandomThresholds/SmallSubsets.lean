module

public import RandomThresholds.SetUnion

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {U : Finset (Fin n)}

lemma tiny_base (hn : 0 < n) (hl : 0 < L n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hs : Band n p) (h : 0 < U.card) (ht : Tiny U) :
    exp 1 * n / U.card * (exp 1 * (inside U).card / (2*(U.card:ℝ)) * p)^2 ≤ tinyRate n := by
  have a : (0:ℝ)<U.card := by exact_mod_cast h
  have e : exp 1 * (inside U).card / (2*(U.card:ℝ)) * p ≤ exp 1 * U.card*p := by
    apply mul_le_mul_of_nonneg_right _ hp.1
    rw [div_le_iff₀ (by positivity),inside_size]
    linarith only [mul_nonneg (exp_pos 1).le a.le,mul_nonneg (exp_pos 1).le (sq_nonneg (U.card:ℝ))]
  have b : (n:ℝ)*U.card*p^2 ≤ 1 / L n^8 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<n)
    have g := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hp.1) hs.2 2
    unfold Tiny at ht
    linarith only [ht,mul_le_mul_of_nonneg_right g
      (show 0 ≤ U.card * L n^8 from by positivity)]
  have := hp.1
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 2)
    (by positivity : 0 ≤ exp 1*n/U.card)).trans
  unfold tinyRate
  calc
    _ = (exp 1)^3 * (n * U.card * p^2) := by field_simp
    _ ≤ _ := by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (exp 1)^3)

lemma tiny_fixed (hn : 0 < n) (hl : 0 < L n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hs : Band n p) (h : 0 < U.card) :
    (n.choose U.card:ℝ) * prob (edges false n) p
      (fun u => Tiny U ∧ 2*U.card ≤ (u ∩ inside U).card) ≤ tinyRate n ^ U.card := by
  have r : 0 ≤ tinyRate n := by unfold tinyRate; positivity
  by_cases ht : Tiny U
  · have a := (many_keys hp (inside_sub U) (2*U.card)).trans
      (choose_scaled (by omega) hp.1)
    rw [Nat.cast_mul,Nat.cast_ofNat,pow_mul] at a
    simp only [ht,true_and]
    apply (mul_le_mul (choose_exp n U.card h) a (prob_bounds _ _ hp _).1 (by positivity)).trans
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (tiny_base hn hl hp hs h ht) _
  · simp [ht,prob,avg,ind,pow_nonneg r]

lemma thin_failure_bound (hn : 0 < n) (hl : 0 < L n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hs : Band n p) (ht : tinyRate n < 1) :
    prob (edges false n) p (fun u => ¬ThinSets u) ≤ tinyRate n/(1-tinyRate n) := by
  apply geo_sets hp (by unfold tinyRate; positivity) ht _
    (fun U u => Tiny U ∧ 2*U.card ≤ (u ∩ inside U).card)
  · intro u _ hu
    unfold ThinSets at hu
    push Not at hu
    exact hu
  · exact fun _ h => tiny_fixed hn hl hp hs h

theorem thin_failure_zero {p : ℕ → ℝ} (hp : Valid p) (hs : ∀ᶠ n in atTop, Band n (p n)) :
    Tendsto (fun n => prob (edges false n) (p n) (fun u => ¬ThinSets u)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (geo_limit tinyRate_zero)
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  filter_upwards [eventually_gt_atTop 0,log_top.eventually (eventually_gt_atTop 0),hs,
    tinyRate_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn hl h e
  exact thin_failure_bound hn hl (hp.closed n) h e

def GoodLocal {n : ℕ} (u : Finset (Edge n)) := LocallySparse u ∧ ThinSets u

theorem goodLocal_failure {p : ℕ → ℝ} (hp : Valid p) (hs : ∀ᶠ n in atTop, Band n (p n)) :
    Tendsto (fun n => prob (edges false n) (p n) (fun u => ¬GoodLocal u)) atTop (𝓝 0) := by
  have e := (local_failure_zero hp hs).add (thin_failure_zero hp hs)
  rw [add_zero] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  apply Eventually.of_forall
  intro n
  apply le_trans _ (prob_or_le _ (hp.closed n) _ _)
  exact prob_mono _ _ (hp.closed n) fun _ _ h => not_and_or.mp h
end RT
