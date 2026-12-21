module

public import RandomThresholds.SparseColor

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n h : ℕ} {p : ℝ}

lemma independent_cost (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hn : 0 < n) (hh : 1 ≤ h) (hd : 64*(h:ℝ)^2 ≤ n*p)
    {m : ℕ} (hm : n ≤ 2*h*m) : 2*(n:ℝ) ≤ p*(m*((m:ℝ)-1)/2) := by
  have a : (n:ℝ) ≤ 2*h*m := by exact_mod_cast hm
  have b : (1:ℝ) ≤ h := by exact_mod_cast hh
  have ge : (2:ℝ) ≤ m := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(h:ℝ) by linarith)
    nlinarith only [b,a,hd,mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg (α := ℝ) n)]
  have g : 16*(n:ℝ) ≤ m^2*p := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<n)
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (m:ℝ)),
      pow_le_pow_left₀ (Nat.cast_nonneg _) a 2]
  have e : (m:ℝ)^2/4 ≤ m*((m:ℝ)-1)/2 := by nlinarith
  linarith only [g,mul_le_mul_of_nonneg_left e hp.1,Nat.cast_nonneg (α := ℝ) n]

theorem independent_bound (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hn : 0 < n) (hh : 1 ≤ h) (hd : 64*(h:ℝ)^2 ≤ n*p) :
    prob (edges false n) p (BigIndependent h) ≤ exp (-(n:ℝ)) := by
  let A := fun (W : Finset (Fin n)) (u : Finset (Edge n)) =>
    n ≤ 2*h*W.card ∧ Disjoint u (inside W)
  have g := cover_bound (edges false n) hp (univ : Finset (Fin n)).powerset
    (BigIndependent h) A (exp (-2*n))
    (fun _ _ ⟨W,e⟩ => ⟨W,mem_powerset.mpr (subset_univ _),e⟩) (by
      intro W _
      by_cases hm : n ≤ 2*h*W.card
      · unfold A
        simp only [hm,true_and]
        rw [prob_avoid _ _ (inside_sub W)]
        apply (pow_absent hp _).trans
        rw [exp_le_exp,inside_size]
        linarith only [independent_cost hp hn hh hd hm]
      · simp [A,hm,prob,avg,ind,(exp_pos _).le])
  rw [card_powerset,card_univ,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at g
  apply g.trans
  have a : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) a n) (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith

def colorParam (n : ℕ) := ⌈10*log (L n)⌉₊

lemma color_lower (n : ℕ) : 10*log (L n) ≤ colorParam n := Nat.le_ceil _

lemma color_top : Tendsto (fun n => (colorParam n:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun n => color_lower n) (ll_top.const_mul_atTop (by norm_num : (0:ℝ)<10))

lemma color_small : ∀ᶠ n in atTop, 64*(colorParam n:ℝ)^2 ≤ 4*L n/5 := by
  have e := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ll_top)
  filter_upwards [e.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/10000)),
    log_top.eventually (eventually_gt_atTop 0),
    ll_top.eventually (eventually_ge_atTop 1)] with n a b c
  change log (L n)^2 * exp (-log (L n)) < 1/10000 at a
  change 0 < L n at b
  change 1 ≤ log (L n) at c
  rw [exp_neg,exp_log b,← div_eq_mul_inv,div_lt_iff₀ b] at a
  have g : (colorParam n:ℝ) ≤ 11*log (L n) := by
    unfold colorParam
    linarith only [c,Nat.ceil_lt_add_one (show 0 ≤ 10*log (L n) by linarith)]
  linarith only [a,b,pow_le_pow_left₀ (Nat.cast_nonneg _) g 2]

theorem independent_zero {p : ℕ → ℝ} (hp : Valid p) (hs : ∀ᶠ n in atTop, Band n (p n)) :
    Tendsto (fun n => prob (edges false n) (p n) (BigIndependent (colorParam n))) atTop (𝓝 0) := by
  have e := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  filter_upwards [hs,eventually_gt_atTop 0,color_small,
    color_top.eventually (eventually_ge_atTop 1)] with n a b c d
  change (1:ℝ) ≤ colorParam n at d
  exact independent_bound (hp.closed n) b (by exact_mod_cast d) (c.trans a.1)
end RT
