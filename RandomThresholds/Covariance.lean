module

public import RandomThresholds.Main

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

lemma covariance_small {a u r ε : ℝ} (h : Bounds a u r)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (e : a < ε ∨ 1-ε < a ∨ u < ε ∨ 1-ε < u) : |r-a*u| < ε := by
  have p := mul_nonneg ha.1 hu.1
  have q := mul_le_of_le_one_right ha.1 hu.2
  have g := mul_le_of_le_one_left hu.1 ha.2
  have b := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hu.2)
  rw [abs_lt]
  rcases e with e|e|e|e <;> constructor <;>
    linarith only [e,p,q,g,b,h.low,h.nn,h.fst,h.snd]

variable {p : ℕ → ℝ}

lemma middle_offset {n : ℕ} {d : Bool} {C : ℝ}
    (a : 2*C ≤ L n) (b : 2*C ≤ log (L n))
    (l : -C ≤ (RT.b d:ℝ)*z p n - L n) (r : (RT.b d:ℝ)*z p n - L n ≤ C) :
    L n/4 ≤ t p n ∧ (RT.b d:ℝ)*z p n - K n ≤ -C := by
  have g : z p n ≤ t p n := mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
  constructor
  · cases d <;> norm_num [RT.b] at l <;> linarith [show 0 ≤ L n from Real.log_natCast_nonneg n]
  · unfold K;linarith

lemma complete_middle {n : ℕ} (hp : Valid p) (hn : 3 ≤ n) (h : L n/4 ≤ t p n) :
    p n^(n.choose 2) ≤ exp (-(L n/4)) := by
  rw [← exp_log (pow_pos (hp n).1 (n.choose 2)),log_pow,exp_le_exp]
  apply le_trans (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (hp n).1) (Nat.cast_nonneg _))
  rw [Nat.cast_choose_two]
  have a : (3:ℝ) ≤ n := by exact_mod_cast hn
  have e : (n:ℝ) ≤ n*((n:ℝ)-1)/2 := by nlinarith
  unfold t at h
  linarith only [h,mul_le_mul_of_nonneg_right e (sub_pos.mpr (hp n).2).le]

theorem asym_core_independence (d : Bool) (hp : Valid p) :
    Approx (fun n => law d n (p n) Rigid)
      (fun n => law d n (p n) Asym * law d n (p n) Core) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have pos : 0 < ε/4 := by linarith
  obtain ⟨a,ha⟩ := eventually_atTop.mp (curveA.top.eventually
    (lt_mem_nhds (show 1-ε/4 < 1 by linarith)))
  obtain ⟨b,hb⟩ := eventually_atBot.mp (curveA.bot.eventually (gt_mem_nhds pos))
  obtain ⟨c,hc⟩ := eventually_atBot.mp (curveF.bot.eventually (gt_mem_nhds pos))
  let C := max a (max (-b) (-c))
  have l : a ≤ C := le_max_left _ _
  have r : -C ≤ b := by linarith only [show -b ≤ C from le_max_of_le_right (le_max_left _ _)]
  have s : -C ≤ c := by linarith only [show -c ≤ C from le_max_of_le_right (le_max_right _ _)]
  obtain ⟨t₀,h₀⟩ := eventually_atTop.mp (dc_top.eventually
    (lt_mem_nhds (show 1-ε/4 < 1 by linarith)))
  obtain ⟨f,hf⟩ := eventually_atTop.mp (curveF.top.eventually
    (lt_mem_nhds (show 1-ε/4 < 1 by linarith)))
  have em := tendsto_exp_neg_atTop_nhds_zero.comp
    (log_top.atTop_div_const (by norm_num : (0:ℝ)<4))
  filter_upwards [(asym_formula d hp).close pos,(graph_core hp).close pos,(digraph_core hp).close pos,
    log_top.eventually (eventually_ge_atTop (2*C)),ll_top.eventually (eventually_ge_atTop (2*C)),
    log_top.eventually (eventually_ge_atTop (4*t₀)),em.eventually (gt_mem_nhds pos),
    (linear_above_K zero_lt_one).eventually (eventually_ge_atTop f),eventually_ge_atTop 3]
    with n aa gg dd e₁ e₂ e₃ e₄ e₅ hn
  rw [Real.dist_eq,sub_zero]
  apply covariance_small (law_bounds d n (hp.closed n)) (prob_bounds _ _ (hp.closed n) _)
    (prob_bounds _ _ (hp.closed n) _)
  by_cases low : (RT.b d:ℝ)*z p n - L n ≤ -C
  · left
    have h : A ((RT.b d:ℝ)*z p n-L n) < ε/4 := hb _ (low.trans r)
    linarith only [aa.2,h,he]
  right
  by_cases high : C ≤ (RT.b d:ℝ)*z p n - L n
  · left
    have h : 1-ε/4 < A ((RT.b d:ℝ)*z p n-L n) := ha _ (l.trans high)
    linarith only [aa.1,h,he]
  right
  obtain ⟨tge,xle⟩ := middle_offset (p := p) (d := d) (n := n) (C := C) e₁ e₂
    (le_of_not_ge low) (le_of_not_ge high)
  have h : F ((RT.b d:ℝ)*z p n-K n) < ε/4 := hc _ (xle.trans s)
  cases d
  · left
    norm_num [RT.b] at h
    change exp (-(L n/4)) < ε/4 at e₄
    linarith only [h,e₄,complete_middle hp hn tge,gg.2,he]
  · rcases le_total (p n) (1-p n) with e|e
    · left
      have g : F (x p n) < ε/4 := by simpa [RT.b,z,min_eq_left e,x,mul_assoc] using h
      have tpos : 0 ≤ t p n := mul_nonneg (by positivity) (sub_pos.mpr (hp n).2).le
      linarith only [dd.2,g,mul_le_of_le_one_right (curveF.pos (x p n)).le (dc_le tpos),he]
    · right
      change 4*t₀ ≤ L n at e₃
      change f ≤ 1*(n:ℝ)-K n at e₅
      have h1 : 1-ε/4 < Dcore (t p n) := h₀ _ (by linarith only [tge,e₃])
      have h2 : 1-ε/4 < F (x p n) := hf _ (by
        unfold x
        linarith only [e₅,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) n)])
      have g := mul_nonneg (sub_nonneg.mpr (curveF.lt (x p n)).le)
        (sub_nonneg.mpr (dc_le (show 0 ≤ t p n from mul_nonneg (by positivity) (sub_pos.mpr (hp n).2).le)))
      linarith only [g,h1,h2,dd.1,he]
end RT
