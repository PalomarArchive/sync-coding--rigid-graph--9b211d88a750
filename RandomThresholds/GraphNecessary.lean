module

public import RandomThresholds.CoreLeaves

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

def GraphNecessary {n : ℕ} (u : Finset (Edge n)) :=
  twoPlus false u ∧ J false (edges false n \ u) = 0

def GraphResidual {n : ℕ} (u : Finset (Edge n)) :=
  GraphNecessary u ∧ ¬ Core (net false u)

def graphCurve (n : ℕ) (r : ℝ) :=
  F (n*min r (1-r) - K n) + r^(n.choose 2)

lemma graph_necessary {n : ℕ} {u : Finset (Edge n)} (hn : 3 ≤ n)
    (hc : Core (net false u)) : GraphNecessary u :=
  ⟨graph_core_twoPlus hn hc,graph_core_complement hc⟩

lemma graph_residual_eq {n : ℕ} (hn : 3 ≤ n) (r : ℝ) :
    prob (edges false n) r GraphResidual =
      prob (edges false n) r GraphNecessary - law false n r Core := by
  unfold law prob avg
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  by_cases h : Core (net false u)
  · simp [ind,GraphResidual,h,graph_necessary hn h]
  · simp [ind,GraphResidual,h]

lemma graph_necessary_bounds (n : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Bounds (prob (edges false n) r (twoPlus false))
      (prob (edges false n) (1-r) (fun u => J false u = 0))
      (prob (edges false n) r GraphNecessary) := by
  rw [← prob_compl]
  exact joint _ hr _ _ _ fun _ => Iff.rfl

lemma K_div_n : Tendsto (fun n : ℕ => K n / n) atTop (𝓝 0) := by
  have e := K_ratio.mul (logpow_small 1)
  rw [mul_zero] at e
  apply e.congr'
  filter_upwards [log_top.eventually (eventually_gt_atTop 0)] with n hn
  have h : L n ≠ 0 := (show 0 < L n from hn).ne'
  rw [pow_one,div_mul_div_cancel₀ h]

lemma linear_above_K {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => a*n-K n) atTop atTop := by
  have e := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos ha)
  apply tendsto_atTop_mono' _ _ e
  filter_upwards [eventually_gt_atTop 0,K_div_n.eventually (gt_mem_nhds (half_pos ha))] with n hn h
  have g := (div_lt_iff₀ (by positivity : (0:ℝ)<n)).mp h
  linarith

lemma max_above_K (p : ℕ → ℝ) :
    Tendsto (fun n : ℕ => n*max (p n) (1-p n)-K n) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (linear_above_K (by norm_num : (0:ℝ)<1/2))
  apply Eventually.of_forall
  intro n
  have h : 1/2 ≤ max (p n) (1-p n) := by
    linarith only [le_max_left (p n) (1-p n),le_max_right (p n) (1-p n)]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

variable {p : ℕ → ℝ}

theorem graph_necessary_uniform (hp : Valid p) :
    Approx (fun n => prob (edges false n) (p n) GraphNecessary)
      (fun n => graphCurve n (p n)) := by
  have ha := twoPlus_uniform false hp
  have hb := no_leaf_uniform hp.flip
  simp only [Approx,leafShift,sizeMean,b,Bool.false_eq_true,ite_false,Nat.cast_one,one_mul,
    sub_sub_cancel] at ha hb
  have hm := curveF.top.comp (max_above_K p)
  have e := ((ha.add hb).add hm).sub (tendsto_const_nhds (x := (1:ℝ)))
  have g := ha.abs.add hb.abs
  simp only [abs_zero,zero_add,sub_self] at e g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' e g ?_ ?_
  · apply Eventually.of_forall
    intro n
    have l := (graph_necessary_bounds n (hp.closed n)).low
    simp only [Function.comp_apply,graphCurve]
    rcases le_total (p n) (1-p n) with h|h
    · rw [max_eq_right h,min_eq_left h]; linarith only [l]
    · rw [max_eq_left h,min_eq_right h]; linarith only [l]
  · apply Eventually.of_forall
    intro n
    have h := graph_necessary_bounds n (hp.closed n)
    dsimp only [graphCurve]
    rcases le_total (p n) (1-p n) with he|he
    · rw [min_eq_left he]
      apply le_trans _ (le_add_of_nonneg_right (abs_nonneg _))
      apply le_trans _ (le_abs_self _)
      linarith only [h.fst,pow_nonneg (hp n).1.le (n.choose 2)]
    · rw [min_eq_right he]
      apply le_trans _ (le_add_of_nonneg_left (abs_nonneg _))
      exact (sub_le_sub h.snd (le_refl _)).trans (le_abs_self _)

theorem graph_core_iff_residual (hp : Valid p) :
    Approx (fun n => law false n (p n) Core)
      (fun n => F (z p n - K n) + p n^(n.choose 2)) ↔
    Tendsto (fun n => prob (edges false n) (p n) GraphResidual) atTop (𝓝 0) := by
  have h := graph_necessary_uniform hp
  unfold Approx at *
  constructor
  · intro e
    have g := h.sub e
    rw [sub_zero] at g
    apply g.congr'
    filter_upwards [eventually_ge_atTop 3] with n hn
    rw [graph_residual_eq hn]
    unfold graphCurve z; ring
  · intro e
    have g := h.sub e
    rw [sub_zero] at g
    apply g.congr'
    filter_upwards [eventually_ge_atTop 3] with n hn
    rw [graph_residual_eq hn]
    unfold graphCurve z; ring
end RT
