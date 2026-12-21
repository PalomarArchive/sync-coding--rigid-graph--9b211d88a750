module

public import RandomThresholds.BadPairs
public import RandomThresholds.DenseWindow
public import RandomThresholds.IsolateWindow

@[expose] public section
noncomputable section
namespace RT
open Filter Topology Real Finset

variable {p : ℕ → ℝ} {c : ℝ}

lemma dense_parameter_one (h : Tendsto (t p) atTop (𝓝 c)) : Tendsto p atTop (𝓝 1) := by
  have inv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have he := (tendsto_const_nhds (x := (1:ℝ))).sub (h.mul inv)
  rw [mul_zero,sub_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold t
  have ne : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma endpoint_limit (hp : Valid p) (h : Tendsto (t p) atTop (𝓝 c)) :
    Tendsto (fun n => endpointProb n (p n)) atTop (𝓝 (exp (-2*c))) := by
  rw [neg_mul]
  apply powers_limit hp (dense_parameter_one h)
  have g := (h.const_mul 2).sub (((tendsto_const_nhds (x := (1:ℝ))).sub
    (dense_parameter_one h)).const_mul 4)
  rw [sub_self,mul_zero,sub_zero] at g
  apply g.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_ofNat,t]
  ring

theorem bad_mean_limit (hp : Valid p) (h : Tendsto (t p) atTop (𝓝 c)) :
    Tendsto (fun n => (n.choose 2:ℝ)*pairProb n (p n)) atTop (𝓝 (mu c)) := by
  have a := scaled_choose_limit (s := fun n => 1-p n) h 2
  have b := endpoint_limit hp h
  have g := a.mul ((b.const_mul 2).sub (b.pow 2))
  have eq : c^2 / (Nat.factorial 2:ℝ) * (2*exp (-2*c)-exp (-2*c)^2) = mu c := by
    unfold mu
    rw [show -4*c = -2*c + -2*c by ring,exp_add]
    norm_num [Nat.factorial]
    ring
  rw [eq] at g
  exact g.congr' (Eventually.of_forall fun n => by dsimp only [pairProb]; ring)

theorem no_bad_bound (n : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    1 - law true n r NoBad ≤ (n.choose 2:ℝ)*pairProb n r := by
  unfold law
  rw [← prob_not,← mean_bad_pairs]
  apply avg_mono _ _ hr
  intro u _
  dsimp only
  rw [no_bad_iff_zero]
  by_cases e : Z (net true u) = 0
  · simp [ind,e]
  · simp [ind,e,Nat.one_le_iff_ne_zero.mpr e]

lemma pair_exp_bound (n : ℕ) (hn : 4 ≤ n) {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    (n.choose 2:ℝ)*pairProb n r ≤ ((n:ℝ)*(1-r))^2 * exp (-((n:ℝ)*(1-r))) := by
  have h : endpointProb n r ≤ exp (-((n:ℝ)*(1-r))) := by
    unfold endpointProb
    rw [← exp_log (pow_pos hr.1 (2*(n-2))),log_pow,exp_le_exp]
    apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hr.1)
        (Nat.cast_nonneg (α := ℝ) (2*(n-2)))).trans
    have g : (n:ℝ) ≤ (↑(2*(n-2)):ℝ) := by exact_mod_cast (show n ≤ 2*(n-2) by omega)
    linarith only [mul_le_mul_of_nonneg_right g (sub_nonneg.mpr hr.2.le)]
  have e : 2*endpointProb n r - endpointProb n r^2 ≤ 2*exp (-((n:ℝ)*(1-r))) :=
    by linarith only [h,sq_nonneg (endpointProb n r)]
  unfold pairProb
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (sq_nonneg _))
    (Nat.cast_nonneg _)).trans
  rw [Nat.cast_choose_two]
  linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (1-r)))
    (exp_pos (-((n:ℝ)*(1-r)))).le]

theorem no_bad_large (hp : Valid p) (h : Tendsto (t p) atTop atTop) :
    Tendsto (fun n => law true n (p n) NoBad) atTop (𝓝 1) := by
  have g := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h)
  rw [sub_zero] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' g tendsto_const_nhds ?_
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).2)
  filter_upwards [eventually_ge_atTop 4] with n hn
  have a := (no_bad_bound n (hp.closed n)).trans (pair_exp_bound n hn (hp n))
  simp only [Function.comp_apply,t]
  linarith only [a]

/-- The large-t portion of the sparse-complement digraph theorem. -/
theorem core_large_sparse_complement (hp : Valid p) (h : Tendsto (t p) atTop atTop)
    (g : ∀ᶠ n in atTop, t p n ≤ L n^4) :
    Tendsto (fun n => law true n (p n) Core) atTop (𝓝 1) :=
  (digon_approx hp g).limit.mpr (no_bad_large hp h)
end RT
