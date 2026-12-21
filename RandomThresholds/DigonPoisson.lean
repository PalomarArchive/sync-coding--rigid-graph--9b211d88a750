module

public import RandomThresholds.PairRecursion

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

lemma BM_zero (n : ℕ) (p : ℝ) : BM n p 0 = 1 := by
  simp [BM,binMoment,avg_const]

/-- Adding a pair gives a factorial moment recurrence. The first term in the
    error comes from overlap, the second from arcs joining different pairs. -/
theorem BM_step (n k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |((k:ℝ)+1)*BM n p (k+1) - BM n p k * ((n.choose 2:ℝ)*pairProb n p)| ≤
      (4*k*((n:ℝ)*(1-p))^(2*k+1) + 8*k*((n:ℝ)*(1-p))^(2*k+2))*(1-p) := by
  rw [BM_sum,BM_sum,← add_one_subset_sum,sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  let R := 4*(k:ℝ)*n*(1-p)^(2*k+2) + (n:ℝ)^2*(8*k*(1-p)^(2*k+3))
  apply le_trans (b := ∑ _S ∈ powersetCard k (edges false n), R)
  · apply sum_le_sum
    intro S h
    obtain ⟨hs,eq⟩ := mem_powersetCard.mp h
    have he := row_error hp hs
    rw [eq] at he
    exact he
  rw [sum_const,nsmul_eq_mul,card_powersetCard]
  have size : (((edges false n).card.choose k):ℝ) ≤ ((n:ℝ)^2)^k := by
    have l : (((edges false n).card.choose k):ℝ) ≤ ((edges false n).card:ℝ)^k := by
      exact_mod_cast Nat.choose_le_pow (edges false n).card k
    exact l.trans (pow_le_pow_left₀ (by positivity) (edge_sq n) _)
  have nn := sub_nonneg.mpr hp.2
  apply (mul_le_mul_of_nonneg_right size (show 0 ≤ R by unfold R; positivity)).trans
  unfold R
  rw [← pow_mul]
  simp only [mul_pow,pow_add]
  exact le_of_eq (by ring)

variable {p : ℕ → ℝ} {c : ℝ}

lemma BM_step_limit (hp : Valid p) (h : Tendsto (t p) atTop (𝓝 c)) (k : ℕ) :
    Tendsto (fun n => ((k:ℝ)+1)*BM n (p n) (k+1) -
      BM n (p n) k * ((n.choose 2:ℝ)*pairProb n (p n))) atTop (𝓝 0) := by
  have e := ((((h.pow (2*k+1)).const_mul (4*(k:ℝ))).add
      ((h.pow (2*k+2)).const_mul (8*(k:ℝ)))).mul
        ((tendsto_const_nhds (x := (1:ℝ))).sub (dense_parameter_one h)))
  rw [sub_self,mul_zero] at e
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [e.eventually (gt_mem_nhds he)] with n hn
  rw [Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt (BM_step n k (hp.closed n)) hn

theorem BM_limit (hp : Valid p) (h : Tendsto (t p) atTop (𝓝 c)) (k : ℕ) :
    Tendsto (fun n => BM n (p n) k) atTop (𝓝 (mu c ^ k / k.factorial)) := by
  induction k with
  | zero => simp [BM_zero]
  | succ k ih =>
    have g := ((BM_step_limit hp h k).add (ih.mul (bad_mean_limit hp h))).div_const ((k:ℝ)+1)
    rw [zero_add] at g
    have eq : mu c ^ k / k.factorial * mu c / ((k:ℝ)+1) =
        mu c ^ (k+1) / (k+1).factorial := by
      rw [Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      simp only [div_eq_mul_inv,mul_inv_rev]; ring
    rw [eq] at g
    apply g.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    rw [sub_add_cancel,mul_div_cancel_left₀ _ (by positivity)]

/-- All atoms of the Poisson distribution for the number of obstructing
    unordered pairs of vertices. -/
theorem bad_pair_poisson (hp : Valid p) (h : Tendsto (t p) atTop (𝓝 c)) (r : ℕ) :
    Tendsto (fun n => law true n (p n) (fun R => Z R = r)) atTop (𝓝 (poissonMass (mu c) r)) :=
  poisson_of_moments (edges true) hp (fun _ u => Z (net true u)) (BM_limit hp h) r

theorem no_bad_window (hp : Valid p) (h : Tendsto (t p) atTop (𝓝 c)) :
    Tendsto (fun n => law true n (p n) NoBad) atTop (𝓝 (Dcore c)) := by
  have g := bad_pair_poisson hp h 0
  simp only [poissonMass,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one] at g
  apply g.congr'
  exact Eventually.of_forall fun n => prob_congr _ _ (fun u _ => (no_bad_iff_zero _).symm)

lemma finite_sparse_complement (h : Tendsto (t p) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, t p n ≤ L n^4 := by
  filter_upwards [h.eventually (gt_mem_nhds (show c < c+1 by linarith)),
    log_top.eventually (eventually_ge_atTop (max 1 (c+1)))] with n hn hl
  change max 1 (c+1) ≤ L n at hl
  have e := le_trans (le_max_left _ _) hl
  have g := le_trans (le_max_right _ _) hl
  exact (le_of_lt hn).trans (g.trans (le_self_pow₀ e (by decide : 4 ≠ 0)))

/-- Dense digraph window. No marginal estimate is assumed. -/
theorem dense_core_limit (hp : Valid p) (h : Tendsto (t p) atTop (𝓝 c)) :
    Tendsto (fun n => law true n (p n) Core) atTop (𝓝 (Dcore c)) :=
  (digon_approx hp (finite_sparse_complement h)).limit.mpr (no_bad_window hp h)
end RT
