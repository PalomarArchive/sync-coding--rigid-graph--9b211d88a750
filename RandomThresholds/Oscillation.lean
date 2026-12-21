module

public import RandomThresholds.Thresholds

@[expose] public section

noncomputable section
namespace RT
open Filter Topology Real Set

variable {p : ℕ → ℝ}

lemma dc_strict {r : ℝ} (hr : 0 < r) : Dcore r < 1 := by
  have h := exp_le_exp.mpr (show -4*r ≤ -2*r by linarith)
  exact exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (sq_pos_of_pos hr)
    (by linarith [exp_pos (-4*r)])))

lemma dc_one_iff {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 < u n) :
    Tendsto (fun n => Dcore (u n)) atTop (𝓝 1) ↔
    Tendsto (fun n => u n + (u n)⁻¹) atTop atTop := by
  constructor
  · intro h
    apply tendsto_atTop.mpr
    intro a
    let m := max a 1
    have hm : 1 ≤ m := le_max_right _ _
    have mpos : 0 < m := zero_lt_one.trans_le hm
    have hmi : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm
    have ne : (Icc m⁻¹ m).Nonempty := ⟨1,hmi,hm⟩
    obtain ⟨v,hv,hv'⟩ := isCompact_Icc.exists_isMaxOn ne dc_cont.continuousOn
    have hvp : 0 < v := (inv_pos.mpr mpos).trans_le hv.1
    filter_upwards [hu,h.eventually (lt_mem_nhds (dc_strict hvp))] with n hn he
    change Dcore v < Dcore (u n) at he
    by_contra! bad
    have ham : a ≤ m := le_max_left _ _
    have hin := inv_pos.mpr hn
    exact (not_le_of_gt he) (hv' (show u n ∈ Icc m⁻¹ m from
      ⟨inv_le_of_inv_le₀ hn (by linarith),by linarith⟩))
  · intro h
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨M,hM⟩ := eventually_atTop.mp (dc_top.eventually (lt_mem_nhds ha))
      have hz : Dcore 0 = 1 := by simp [Dcore,mu]
      have h0 : a < Dcore 0 := hz.symm ▸ ha
      obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
        ((dc_cont.tendsto 0).eventually (lt_mem_nhds h0))
      filter_upwards [hu,h.eventually (eventually_ge_atTop (M+δ⁻¹))] with n hn he
      rcases le_or_gt M (u n) with ge|lt
      · exact hM _ ge
      · change M+δ⁻¹ ≤ u n + (u n)⁻¹ at he
        have hi := (inv_lt_inv₀ hδ hn).mp (show δ⁻¹ < (u n)⁻¹ by linarith)
        exact hd (by rw [Real.dist_eq,sub_zero,abs_of_pos hn]; exact hi)
    · intro a ha
      filter_upwards [hu] with n hn
      exact (dc_strict hn).trans ha

theorem core_digraph_one_iff (hp : Valid p) (h : Marginals p) :
    Tendsto (fun n => law true n (p n) Core) atTop (𝓝 1) ↔
    Tendsto (x p) atTop atTop ∧ Tendsto (fun n => t p n + (t p n)⁻¹) atTop atTop := by
  have nn (n : ℕ) : 0 ≤ t p n := mul_nonneg (by positivity) (sub_nonneg.mpr (hp n).2.le)
  have pos : ∀ᶠ n in atTop, 0 < t p n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_pos (by positivity) (sub_pos.mpr (hp n).2)
  rw [h.du.limit,← dc_one_iff pos,← curveF.toOne]
  constructor
  · intro g
    constructor
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' g tendsto_const_nhds
        (Eventually.of_forall fun n => mul_le_of_le_one_right (curveF.pos _).le (dc_le (nn n)))
        (Eventually.of_forall fun _ => (curveF.lt _).le)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' g tendsto_const_nhds
        (Eventually.of_forall fun _ => mul_le_of_le_one_left (dc_pos _).le (curveF.lt _).le)
        (Eventually.of_forall fun n => dc_le (nn n))
  · rintro ⟨a,c⟩
    simpa using a.mul c

def w (p : ℕ → ℝ) (n : ℕ) := (n:ℝ)^2*(1-p n)
def upperG (p : ℕ → ℝ) (n : ℕ) := max (z p n - K n) (-log (w p n))

lemma power_upper {n : ℕ} (hp : Valid p) (hn : 2 ≤ n) :
    p n^(n.choose 2) ≤ exp (-(w p n)/4) := by
  rw [← exp_log (pow_pos (hp n).1 (n.choose 2)),log_pow,exp_le_exp]
  apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (hp n).1)
    (Nat.cast_nonneg (α := ℝ) (n.choose 2))).trans
  rw [Nat.cast_choose_two]
  have ge : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold w
  linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr ge))
    (sub_nonneg.mpr (hp n).2.le)]

lemma power_lower {n : ℕ} (hp : Valid p) (hn : 1/2 ≤ p n) :
    exp (-(w p n)) ≤ p n^(n.choose 2) := by
  rw [← exp_log (pow_pos (hp n).1 (n.choose 2)),log_pow,exp_le_exp]
  have h := log_le_sub_one_of_pos (inv_pos.mpr (hp n).1)
  rw [log_inv] at h
  have g := mul_le_mul_of_nonneg_right h (hp n).1.le
  rw [sub_mul,inv_mul_cancel₀ (hp n).1.ne',one_mul] at g
  have b : -2*(1-p n) ≤ log (p n) := by
    apply le_of_mul_le_mul_right _ (hp n).1
    linarith only [g,mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr (hp n).2.le)]
  apply le_trans _ (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) (n.choose 2)))
  rw [Nat.cast_choose_two]
  unfold w
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr (hp n).2.le)]

lemma small_w_dense (C : ℝ) : ∀ᶠ n in atTop, w p n ≤ C → 1/2 ≤ p n := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2*C)),eventually_ge_atTop 1] with n he hn
  change 2*C ≤ (n:ℝ) at he
  have a : (1:ℝ) ≤ n := by exact_mod_cast hn
  have b : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  intro e
  unfold w at e
  by_contra! bad
  have h := mul_pos (show (0:ℝ) < (n:ℝ)^2 by linarith) (sub_pos.mpr bad)
  linarith

theorem core_graph_zero_iff (hp : Valid p) (h : Marginals p) :
    Tendsto (fun n => law false n (p n) Core) atTop (𝓝 0) ↔
    Tendsto (fun n => z p n - K n) atTop atBot ∧ Tendsto (w p) atTop atTop := by
  constructor
  · intro e
    have g := h.gu.limit.mp e
    constructor
    · apply curveF.toZero.mp
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g
        (Eventually.of_forall fun _ => (curveF.pos _).le)
        (Eventually.of_forall fun n => le_add_of_nonneg_right (pow_nonneg (hp n).1.le _))
    · apply tendsto_atTop.mpr
      intro C
      filter_upwards [small_w_dense (p := p) C,g.eventually (gt_mem_nhds (exp_pos (-C)))] with n he hn
      by_contra! bad
      have a := (exp_le_exp.mpr (neg_le_neg bad.le)).trans (power_lower hp (he bad.le))
      exact not_lt_of_ge (a.trans (le_add_of_nonneg_left (curveF.pos _).le)) hn
  · rintro ⟨e,g⟩
    exact (core_graph_approx hp h g).limit.mpr (curveF.bot.comp e)


lemma small_w_offset (hp : Valid p) (T C : ℝ) :
    ∀ᶠ n in atTop, w p n ≤ T → z p n - K n ≤ C := by
  filter_upwards [log_top.eventually (eventually_ge_atTop (T-C)),
    ll_top.eventually (eventually_ge_atTop 0),eventually_ge_atTop 1] with n h1 h2 hn
  change T-C ≤ L n at h1
  change 0 ≤ log (L n) at h2
  intro hw
  have le : z p n ≤ t p n := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  have nn : 0 ≤ t p n := mul_nonneg (by positivity) (sub_nonneg.mpr (hp n).2.le)
  have g := le_mul_of_one_le_left nn (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have b : t p n ≤ w p n := by simpa [t,w,pow_two,mul_assoc] using g
  unfold K
  linarith

theorem core_graph_one_iff (hp : Valid p) (h : Marginals p) :
    Tendsto (fun n => law false n (p n) Core) atTop (𝓝 1) ↔
    Tendsto (upperG p) atTop atTop := by
  constructor
  · intro e
    have g := h.gu.limit.mp e
    apply tendsto_atTop.mpr
    intro C
    let D := exp (-exp (-C)/4)
    have hd : D < 1 := exp_lt_one_iff.mpr (by linarith [exp_pos (-C)])
    let a := (1+F C)/2
    let v := (1+D)/2
    have ha : a < 1 := by unfold a; linarith [curveF.lt C]
    have hv : v < 1 := by unfold v; linarith
    obtain ⟨W,hW⟩ := near_zero curveF.bot (show 0 < v-D by unfold v; linarith)
    obtain ⟨U,hU⟩ := eventually_atTop.mp (tendsto_exp_neg_atTop_nhds_zero.eventually
      (gt_mem_nhds (show 0 < a-F C by unfold a; linarith [curveF.lt C])))
    filter_upwards [g.eventually (lt_mem_nhds ha),g.eventually (lt_mem_nhds hv),
      small_w_offset hp (4*U) W,eventually_ge_atTop 2] with n h₁ h₂ hs hn
    change a < F (z p n - K n) + p n^(n.choose 2) at h₁
    change v < F (z p n - K n) + p n^(n.choose 2) at h₂
    by_contra! bad
    obtain ⟨hx,hy⟩ := max_lt_iff.mp bad
    have up := power_upper hp hn
    rcases le_total (4*U) (w p n) with large|sm
    · have tiny : exp (-(w p n)/4) < a-F C := by
        rw [neg_div]
        exact hU _ (by linarith)
      linarith only [up,h₁,tiny,curveF.mono hx.le]
    · have pos : 0 < w p n := mul_pos (by positivity) (sub_pos.mpr (hp n).2)
      have ge := (lt_log_iff_exp_lt pos).mp (show -C < log (w p n) by linarith)
      have bd : exp (-(w p n)/4) ≤ D := exp_le_exp.mpr (by linarith)
      linarith only [up,h₂,bd,hW _ (hs sm)]
  · intro g
    apply tendsto_order.mpr
    refine ⟨?_,fun a ha => Eventually.of_forall fun n =>
      lt_of_le_of_lt (prob_bounds _ _ (hp.closed n) _).2 ha⟩
    intro a ha
    let v := (1+a)/2
    have hv : v < 1 := by unfold v; linarith
    have av : 0 < v-a := by unfold v; linarith
    obtain ⟨C,hC⟩ := eventually_atTop.mp (curveF.top.eventually (lt_mem_nhds hv))
    filter_upwards [g.eventually (eventually_ge_atTop C),h.gu.close av,
      small_w_dense (p := p) (exp (-C)),eventually_gt_atTop 0] with n hn he hs hn'
    have low := he.1
    rcases le_max_iff.mp (show C ≤ upperG p n from hn) with h₁|h₂
    · have u : v < F (z p n - K n) := hC _ h₁
      linarith only [low,u,pow_nonneg (hp n).1.le (n.choose 2)]
    · have pos : 0 < w p n := mul_pos (by positivity) (sub_pos.mpr (hp n).2)
      have g' : w p n ≤ exp (-C) :=
        (log_le_iff_le_exp pos).mp (by linarith)
      have lower : F C ≤ p n^(n.choose 2) :=
        (exp_le_exp.mpr (neg_le_neg g')).trans (power_lower hp (hs g'))
      have u : v < F C := hC _ le_rfl
      linarith only [low,u,lower,curveF.pos (z p n - K n)]
end RT
