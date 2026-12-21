module

public import RandomThresholds.MovedKeys
public import RandomThresholds.UniformIsolates
public import RandomThresholds.Digons

@[expose] public section
noncomputable section
namespace RT
open Real Filter Topology Finset Equiv
open scoped Classical

lemma geom_upper {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) (n : ℕ) :
    ∑ k ∈ range n, x^(k+1) ≤ x/(1-x) := by
  simp_rw [pow_succ]
  rw [← sum_mul,le_div_iff₀ (sub_pos.mpr hu)]
  have h := congrArg (fun a => a * x) (geom_sum_mul x n)
  linarith only [h,mul_nonneg (pow_nonneg hx n) hx]

variable {n : ℕ} {p : ℝ}

lemma witness_aut {R : Network (Fin n)} (h : ¬Asym R) :
    ∃ σ : Perm (Fin n), σ ≠ 1 ∧ Auto R σ := by
  unfold Asym at h
  push Not at h
  obtain ⟨f,hf,hne⟩ := h
  exact ⟨Equiv.ofBijective f hf.1, fun he => hne (congrArg Equiv.toFun he),hf⟩

/-- A support-size union bound. A factor n^k is absorbed in the exponential.
    The event B may impose additional restrictions on the sampled keys. -/
theorem permutation_bound (d : Bool) (hn : 1 < n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (B : Finset (Edge n) → Prop) (f : Perm (Fin n) → Finset (Edge n) → Prop)
    (witness : ∀ u, u ⊆ edges d n → B u → ∃ σ, σ ≠ 1 ∧ f σ u)
    {δ : ℝ} (hd : 0 < δ)
    (bound : ∀ σ, σ ≠ 1 → prob (edges d n) p (f σ) ≤
      exp (-(L n+δ)*σ.support.card)) :
    prob (edges d n) p B ≤ exp (-δ) / (1-exp (-δ)) := by
  let Y := fun (k : ℕ) (u : Finset (Edge n)) => ∃ σ ∈ permutations n (k+1), f σ u
  have cov : prob (edges d n) p B ≤ prob (edges d n) p (fun u => ∃ k ∈ range n, Y k u) := by
    apply prob_mono _ _ hp
    intro u hu hb
    obtain ⟨σ,hne,hf⟩ := witness u hu hb
    have le : σ.support.card ≤ n := by simpa using card_le_univ σ.support
    have pos : σ.support.card ≠ 0 := fun e => hne (Perm.card_support_eq_zero.mp e)
    exact ⟨σ.support.card-1,mem_range.mpr (by omega),σ,mem_filter.mpr ⟨mem_univ _,by omega⟩,hf⟩
  apply cov.trans
  apply (prob_union_le _ _ hp _ Y).trans
  apply le_trans _ (geom_upper (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos hd)) n)
  apply sum_le_sum
  intro k _
  have up : prob (edges d n) p (Y k) ≤ (permutations n (k+1)).card *
      exp (-(L n+δ)*(↑(k+1:ℕ):ℝ)) := by
    apply cover_bound _ hp _ _ f _ (fun _ _ h => h)
    intro σ h
    have e := (mem_filter.mp h).2
    have ne : σ ≠ 1 := fun eq => by
      have := Perm.card_support_eq_zero.mpr eq
      omega
    rw [← e]
    exact bound σ ne
  apply up.trans
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (count_permutations n (k+1)))
    (exp_pos _).le).trans
  rw [Nat.cast_pow]
  have eq : (n:ℝ)^(k+1) = exp ((↑(k+1:ℕ):ℝ)*L n) := by
    rw [exp_nat_mul,L,exp_log (by positivity)]
  rw [eq,← exp_add,← exp_nat_mul]
  exact exp_le_exp.mpr (by linarith)

lemma crude_moved (d : Bool) (σ : Perm (Fin n)) (hn : 9 ≤ n) :
    (σ.support.card:ℝ) * n / 3 ≤
      (b d:ℝ)*σ.support.card*(n-((σ.support.card:ℝ)+1)/2) - σ.support.card := by
  have le : (σ.support.card:ℝ) ≤ n := by exact_mod_cast (show σ.support.card ≤ n by
    simpa using card_le_univ σ.support)
  have ng : (9:ℝ) ≤ n := by exact_mod_cast hn
  have a := mul_nonneg (Nat.cast_nonneg (α := ℝ) σ.support.card) (sub_nonneg.mpr le)
  have c := mul_nonneg (Nat.cast_nonneg (α := ℝ) σ.support.card) (sub_nonneg.mpr ng)
  cases d <;> norm_num [b] <;> linarith

theorem central_asym_bound (d : Bool) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hn : 9 ≤ n) (h : 6*L n ≤ (n:ℝ)*p*(1-p)) :
    law d n p (fun R => ¬Asym R) ≤ exp (-L n)/(1-exp (-L n)) := by
  have pos : 0 < L n := log_pos (by exact_mod_cast (show 1 < n by omega))
  apply permutation_bound d (by omega) hp _ (fun σ u => Auto (net d u) σ)
    (fun _ _ he => witness_aut he) pos
  intro σ _
  apply (auto_bound d σ hp).trans
  apply exp_le_exp.mpr
  have e := mul_le_mul_of_nonneg_left (crude_moved d σ hn) (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
  linarith only [e,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) σ.support.card)]

theorem central_asym (d : Bool) {p : ℕ → ℝ} (hp : Valid p)
    (h : ∀ᶠ n : ℕ in atTop, 6*L n ≤ (n:ℝ)*p n*(1-p n)) :
    Tendsto (fun n => law d n (p n) Asym) atTop (𝓝 1) := by
  have hs := tendsto_exp_neg_atTop_nhds_zero.comp log_top
  have hq := hs.div ((tendsto_const_nhds (x := (1:ℝ))).sub hs) (by norm_num)
  have low := (tendsto_const_nhds (x := (1:ℝ))).sub hq
  norm_num at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).2)
  filter_upwards [h,eventually_ge_atTop 9] with n he hn
  have up := central_asym_bound d (hp.closed n) hn he
  unfold law at up ⊢
  rw [prob_not _ _ (fun u => Asym (net d u))] at up
  linarith
end RT
