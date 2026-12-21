module

public import RandomThresholds.Asymmetry
public import RandomThresholds.DenseWindow
public import RandomThresholds.Minimum

@[expose] public section

noncomputable section
namespace RT
open Real Filter Topology

variable {p : ℕ → ℝ} {c : ℝ}

def Threshold (probability offset : ℕ → ℝ) : Prop :=
  (Tendsto probability atTop (𝓝 1) ↔ Tendsto offset atTop atTop) ∧
  (Tendsto probability atTop (𝓝 0) ↔ Tendsto offset atTop atBot)

lemma Curve.threshold {f : ℝ → ℝ} (hf : Curve f) {u v : ℕ → ℝ}
    (h : Approx u (fun n => f (v n))) : Threshold u v :=
  ⟨h.limit.trans hf.toOne, h.limit.trans hf.toZero⟩

theorem asymmetry_thresholds (hp : Valid p) :
    Threshold (fun n => law false n (p n) Asym) (fun n => z p n - L n) ∧
    Threshold (fun n => law true n (p n) Asym) (fun n => 2*z p n - L n) :=
  ⟨curveA.threshold (graph_asymmetry hp),curveA.threshold (digraph_asymmetry hp)⟩

theorem threshold_table (hp : Valid p) (h : Marginals p) :
    Threshold (fun n => law false n (p n) Asym) (fun n => z p n - L n) ∧
    Threshold (fun n => law true n (p n) Asym) (fun n => 2*z p n - L n) ∧
    Threshold (fun n => law false n (p n) Rigid) (fun n => z p n - K n) ∧
    Threshold (fun n => law true n (p n) Rigid) (fun n => min (x p n) (y p n)) := by
  have r := formulas_of_marginals hp h
  exact ⟨curveA.threshold h.ga,curveA.threshold h.da,curveF.threshold r.gr,
    r.dr.limit.trans (product_one curveF curveA),r.dr.limit.trans (product_zero curveF curveA)⟩

lemma xy_top (p : ℕ → ℝ) : Tendsto (fun n => x p n + y p n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventual_gap (a/2)] with n hn
  unfold x y t
  linarith only [hn.1,hn.2]

theorem asym_graph_window (hp : Valid p)
    (e : Tendsto (fun n => z p n - L n) atTop (𝓝 c)) :
    Tendsto (fun n => law false n (p n) Asym) atTop (𝓝 (A c)) := curveA.window (graph_asymmetry hp) e

theorem asym_digraph_window (hp : Valid p)
    (e : Tendsto (fun n => 2*z p n - L n) atTop (𝓝 c)) :
    Tendsto (fun n => law true n (p n) Asym) atTop (𝓝 (A c)) := curveA.window (digraph_asymmetry hp) e

theorem rigid_graph_window (hp : Valid p) (h : Marginals p)
    (e : Tendsto (fun n => z p n - K n) atTop (𝓝 c)) :
    Tendsto (fun n => law false n (p n) Rigid) atTop (𝓝 (F c)) :=
  curveF.window (graph_rigidity hp h) e

theorem rigid_digraph_sparse (hp : Valid p) (h : Marginals p)
    (e : Tendsto (x p) atTop (𝓝 c)) :
    Tendsto (fun n => law true n (p n) Rigid) atTop (𝓝 (F c)) := by
  have a : Tendsto (y p) atTop atTop := by simpa using (xy_top p).atTop_add e.neg
  apply (digraph_rigidity hp h).limit.mpr
  simpa [Function.comp_def] using ((curveF.cont.tendsto c).comp e).mul (curveA.top.comp a)

theorem rigid_digraph_dense (hp : Valid p) (h : Marginals p)
    (e : Tendsto (y p) atTop (𝓝 c)) :
    Tendsto (fun n => law true n (p n) Rigid) atTop (𝓝 (A c)) := by
  have a : Tendsto (x p) atTop atTop := by simpa using (xy_top p).atTop_add e.neg
  apply (digraph_rigidity hp h).limit.mpr
  simpa [Function.comp_def] using (curveF.top.comp a).mul ((curveA.cont.tendsto c).comp e)

lemma x_dense (hd : ∀ᶠ n in atTop, 1/2 ≤ p n) : Tendsto (x p) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [hd,eventual_gap a] with n hn he
  unfold x
  linarith only [he.1,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) n)]

theorem core_digraph_dense (h : Marginals p) (hd : ∀ᶠ n in atTop, 1/2 ≤ p n)
    (e : Tendsto (t p) atTop (𝓝 c)) :
    Tendsto (fun n => law true n (p n) Core) atTop (𝓝 (Dcore c)) := by
  apply h.du.limit.mpr
  simpa [Function.comp_def] using (curveF.top.comp (x_dense hd)).mul ((dc_cont.tendsto c).comp e)

theorem core_digraph_large (h : Marginals p) (hd : ∀ᶠ n in atTop, 1/2 ≤ p n)
    (e : Tendsto (t p) atTop atTop) :
    Tendsto (fun n => law true n (p n) Core) atTop (𝓝 1) := by
  apply h.du.limit.mpr
  simpa [Function.comp_def] using (curveF.top.comp (x_dense hd)).mul (dc_top.comp e)

lemma sparse_t (hs : ∀ᶠ n in atTop, p n ≤ 1/2) : Tendsto (t p) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [hs,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2*a))] with n hn he
  change 2*a ≤ (n:ℝ) at he
  unfold t
  linarith only [he,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) n)]

theorem core_digraph_sparse (h : Marginals p) (hs : ∀ᶠ n in atTop, p n ≤ 1/2) :
    Approx (fun n => law true n (p n) Core) (fun n => F (x p n)) := by
  have a := dc_top.comp (sparse_t hs)
  have g := a.sub (tendsto_const_nhds (x := (1:ℝ)))
  rw [sub_self] at g
  have l := (show Tendsto _ _ _ from h.du).add g
  rw [zero_add] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l h.du ?_ ?_
  · filter_upwards [hs] with n hn
    have pos : 0 ≤ t p n := mul_nonneg (by positivity) (by linarith)
    have he := product_bounds (curveF.pos (x p n)) (curveF.lt _).le (dc_pos _) (dc_le pos)
    simp only [Function.comp_apply]
    linarith only [he.1]
  · filter_upwards [hs] with n hn
    have pos : 0 ≤ t p n := mul_nonneg (by positivity) (by linarith)
    exact sub_le_sub_left (mul_le_of_le_one_right (curveF.pos _).le (dc_le pos)) _

theorem core_graph_approx (hp : Valid p) (h : Marginals p)
    (hg : Tendsto (fun n : ℕ => (n:ℝ)^2*(1-p n)) atTop atTop) :
    Approx (fun n => law false n (p n) Core) (fun n => F (z p n - K n)) := by
  have e := (show Tendsto _ _ _ from h.gu).add (complete_zero hp hg)
  rw [zero_add] at e
  exact e.congr' (Eventually.of_forall fun n => by dsimp only; ring)

lemma square_large (h : Tendsto (t p) atTop atTop) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(1-p n)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ h
  filter_upwards [h.eventually (eventually_ge_atTop 0),eventually_ge_atTop 1] with n he hn
  have e := le_mul_of_one_le_left (show 0 ≤ t p n from he)
    (show (1:ℝ) ≤ n by exact_mod_cast hn)
  simpa [t,pow_two,mul_assoc] using e

theorem core_graph_sparse (hp : Valid p) (h : Marginals p) (hs : ∀ᶠ n in atTop, p n ≤ 1/2) :
    Approx (fun n => law false n (p n) Core) (fun n => F ((n:ℝ)*p n - K n)) := by
  apply (show Tendsto _ _ _ from core_graph_approx hp h (square_large (sparse_t hs))).congr'
  filter_upwards [hs] with n hn
  simp only [z,min_eq_left (show p n ≤ 1-p n by linarith)]

lemma graph_dense_shift (hd : ∀ᶠ n in atTop, 1/2 ≤ p n) :
    (fun n => z p n - K n) =ᶠ[atTop] (fun n => t p n - K n) := by
  filter_upwards [hd] with n hn
  simp only [z,t,min_eq_right (show 1-p n ≤ p n by linarith)]

lemma dense_scale (he : ∃ C, ∀ᶠ n in atTop, C ≤ t p n - K n) :
    Tendsto (t p) atTop atTop := by
  obtain ⟨C,hC⟩ := he
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [hC,log_top.eventually (eventually_ge_atTop (a-C)),
    ll_top.eventually (eventually_ge_atTop 0)] with n hn h1 h2
  change a-C ≤ L n at h1
  change 0 ≤ log (L n) at h2
  unfold K at hn
  linarith

theorem core_graph_dense_finite (hp : Valid p) (h : Marginals p)
    (hd : ∀ᶠ n in atTop, 1/2 ≤ p n) (he : Tendsto (fun n => t p n - K n) atTop (𝓝 c)) :
    Tendsto (fun n => law false n (p n) Core) atTop (𝓝 (F c)) := by
  have g := dense_scale (p := p) ⟨c-1,he.eventually (le_mem_nhds (by linarith : c-1<c))⟩
  exact curveF.window (core_graph_approx hp h (square_large g)) (he.congr' (graph_dense_shift hd).symm)

theorem core_graph_dense_one (hp : Valid p) (h : Marginals p)
    (hd : ∀ᶠ n in atTop, 1/2 ≤ p n) (he : Tendsto (fun n => t p n - K n) atTop atTop) :
    Tendsto (fun n => law false n (p n) Core) atTop (𝓝 1) := by
  have g := dense_scale (p := p) ⟨0,he.eventually (eventually_ge_atTop 0)⟩
  exact (curveF.threshold (core_graph_approx hp h (square_large g))).1.mpr
    (he.congr' (graph_dense_shift hd).symm)

theorem core_graph_dense_zero (hp : Valid p) (h : Marginals p)
    (hd : ∀ᶠ n in atTop, 1/2 ≤ p n) (he : Tendsto (fun n => t p n - K n) atTop atBot)
    (hg : Tendsto (fun n : ℕ => (n:ℝ)^2*(1-p n)) atTop atTop) :
    Tendsto (fun n => law false n (p n) Core) atTop (𝓝 0) :=
  (curveF.threshold (core_graph_approx hp h hg)).2.mpr (he.congr' (graph_dense_shift hd).symm)

theorem core_digraph_zero_iff (hp : Valid p) (h : Marginals p) :
    Tendsto (fun n => law true n (p n) Core) atTop (𝓝 0) ↔ Tendsto (x p) atTop atBot := by
  rw [h.du.limit]
  have nn (n : ℕ) : 0 ≤ t p n := mul_nonneg (by positivity) (sub_nonneg.mpr (hp n).2.le)
  constructor
  · intro he
    obtain ⟨s,_,_,_,_,hm⟩ := unique_minimum
    apply tendsto_atBot.mpr
    intro a
    filter_upwards [he.eventually (gt_mem_nhds (mul_pos (curveF.pos a) (dc_pos s)))] with n hn
    by_contra! bad
    have e : Dcore s ≤ Dcore (t p n) := by
      rcases eq_or_ne (t p n) s with eq|ne
      · exact eq ▸ le_rfl
      · exact (hm _ (nn n) ne).le
    exact not_lt_of_ge (mul_le_mul (curveF.mono bad.le) e (dc_pos _).le (curveF.pos _).le) hn
  · intro he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (curveF.bot.comp he)
      (Eventually.of_forall fun _ => (mul_pos (curveF.pos _) (dc_pos _)).le)
      (Eventually.of_forall fun n => mul_le_of_le_one_right (curveF.pos _).le (dc_le (nn n)))
end RT
