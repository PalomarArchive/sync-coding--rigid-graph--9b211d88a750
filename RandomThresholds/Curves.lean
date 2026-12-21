module

public import RandomThresholds.Law

@[expose] public section

noncomputable section
namespace RT
open Real Filter Topology

def L (n : ℕ) := log n
def K (n : ℕ) := L n + log (L n)
def F (x : ℝ) := exp (-exp (-x))
def A (x : ℝ) := (1 + exp (-x)) * F x
def mu (x : ℝ) := x^2 * (exp (-2*x) - exp (-4*x)/2)
def Dcore (x : ℝ) := exp (-mu x)
def Approx (f g : ℕ → ℝ) := Tendsto (fun n => f n - g n) atTop (𝓝 0)

lemma Approx.limit {f g : ℕ → ℝ} {a : ℝ} (h : Approx f g) :
    Tendsto f atTop (𝓝 a) ↔ Tendsto g atTop (𝓝 a) := by
  unfold Approx at h
  constructor
  · intro t; simpa using t.sub h
  · intro t; simpa using h.add t

structure Curve (f : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < f x
  lt : ∀ x, f x < 1
  mono : Monotone f
  top : Tendsto f atTop (𝓝 1)
  bot : Tendsto f atBot (𝓝 0)
  cont : Continuous f

lemma curveF : Curve F := by
  constructor
  · exact fun x => exp_pos _
  · intro x; exact exp_lt_one_iff.mpr (neg_neg_of_pos (exp_pos _))
  · intro a b h
    exact exp_le_exp.mpr (neg_le_neg (exp_le_exp.mpr (neg_le_neg h)))
  · unfold F; simpa [F] using tendsto_exp_neg_atTop_nhds_zero.neg.rexp
  · exact tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
  · unfold F; fun_prop

lemma curveA : Curve A := by
  constructor
  · intro x; exact mul_pos (by positivity) (curveF.pos x)
  · intro x
    unfold A F
    rw [exp_neg (exp _), ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _), one_mul, add_comm]
    exact add_one_lt_exp (exp_pos _).ne'
  · intro a b hab
    let u := exp (-a)
    let v := exp (-b)
    have h : v ≤ u := exp_le_exp.mpr (neg_le_neg hab)
    have h₁ : (1+u) ≤ (1+v) * exp (u-v) := by
      have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (u-v)) (show 0 ≤ 1+v by unfold v; positivity)
      nlinarith [mul_nonneg (show 0 ≤ v by exact (exp_pos _).le) (sub_nonneg.mpr h)]
    change (1+u) * exp (-u) ≤ (1+v) * exp (-v)
    apply le_trans (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le)
    rw [mul_assoc, ← exp_add, show u-v + -u = -v by ring]
  · have h := (tendsto_const_nhds (x := (1:ℝ)) |>.add tendsto_exp_neg_atTop_nhds_zero).mul curveF.top
    unfold A; simpa [A] using h
  · have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
    unfold A F; simpa [A,F,add_mul,Function.comp_def] using curveF.bot.add h
  · unfold A F; fun_prop

lemma dc_pos (t : ℝ) : 0 < Dcore t := exp_pos _

lemma dc_le {t : ℝ} (ht : 0 ≤ t) : Dcore t ≤ 1 := by
  have e := Real.exp_le_exp.mpr (show -4*t ≤ -2*t by linarith)
  apply exp_le_one_iff.mpr
  apply neg_nonpos.mpr
  exact mul_nonneg (sq_nonneg t) (by linarith [exp_pos (-4*t)])

lemma dc_top : Tendsto Dcore atTop (𝓝 1) := by
  have t : Tendsto (fun x : ℝ => x * exp (-x)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h := ((t.pow 2).mul ((tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_exp_neg_atTop_nhds_zero.pow 2).div_const 2))).neg.rexp
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,neg_zero,exp_zero] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  unfold Dcore mu
  rw [show -2*x = -x + -x by ring, show -4*x = (-x + -x) + (-x + -x) by ring,
      exp_add (-x + -x),exp_add]
  congr 1
  ring

lemma dc_cont : Continuous Dcore := by unfold Dcore mu; fun_prop

variable {f g : ℝ → ℝ} {x y z : ℕ → ℝ}

theorem Curve.toOne (c : Curve f) :
    Tendsto (fun n => f (x n)) atTop (𝓝 1) ↔ Tendsto x atTop atTop := by
  refine ⟨fun h => tendsto_atTop.mpr fun a => ?_, fun h => c.top.comp h⟩
  filter_upwards [h.eventually (lt_mem_nhds (c.lt a))] with n hn
  exact (lt_of_not_ge (fun h' => not_lt_of_ge (c.mono h') hn)).le

theorem Curve.toZero (c : Curve f) :
    Tendsto (fun n => f (x n)) atTop (𝓝 0) ↔ Tendsto x atTop atBot := by
  refine ⟨fun h => tendsto_atBot.mpr fun a => ?_, fun h => c.bot.comp h⟩
  filter_upwards [h.eventually (gt_mem_nhds (c.pos a))] with n hn
  exact (lt_of_not_ge (fun h' => not_lt_of_ge (c.mono h') hn)).le

theorem Curve.window (c : Curve f) (h : Approx y (fun n => f (x n)))
    {a : ℝ} (hx : Tendsto x atTop (𝓝 a)) : Tendsto y atTop (𝓝 (f a)) :=
  h.limit.mpr ((c.cont.tendsto a).comp hx)

theorem product_one (cf : Curve f) (cg : Curve g) :
    Tendsto (fun n => f (x n) * g (y n)) atTop (𝓝 1) ↔
      Tendsto (fun n => min (x n) (y n)) atTop atTop := by
  constructor
  · intro h
    have fx : Tendsto (fun n => f (x n)) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
        (Eventually.of_forall fun n => mul_le_of_le_one_right (cf.pos _).le (cg.lt _).le)
        (Eventually.of_forall fun _ => (cf.lt _).le)
    have gy : Tendsto (fun n => g (y n)) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
        (Eventually.of_forall fun n => mul_le_of_le_one_left (cg.pos _).le (cf.lt _).le)
        (Eventually.of_forall fun _ => (cg.lt _).le)
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [(cf.toOne.mp fx).eventually (eventually_ge_atTop a), (cg.toOne.mp gy).eventually (eventually_ge_atTop a)] with n h₁ h₂
    exact le_min h₁ h₂
  · intro h
    have a := cf.top.comp (tendsto_atTop_mono (fun n => min_le_left (x n) (y n)) h)
    have b := cg.top.comp (tendsto_atTop_mono (fun n => min_le_right (x n) (y n)) h)
    simpa [Function.comp_def] using a.mul b

theorem product_zero (cf : Curve f) (cg : Curve g) :
    Tendsto (fun n => f (x n) * g (y n)) atTop (𝓝 0) ↔
      Tendsto (fun n => min (x n) (y n)) atTop atBot := by
  constructor
  · intro h
    apply tendsto_atBot.mpr
    intro a
    filter_upwards [h.eventually (gt_mem_nhds (mul_pos (cf.pos a) (cg.pos a)))] with n hn
    by_contra! e
    exact not_lt_of_ge (mul_le_mul (cf.mono (lt_min_iff.mp e).1.le)
      (cg.mono (lt_min_iff.mp e).2.le) (cg.pos _).le (cf.pos _).le) hn
  · intro h
    have b := (cf.bot.comp h).add (cg.bot.comp h)
    rw [zero_add] at b
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
      (Eventually.of_forall fun _ => (mul_pos (cf.pos _) (cg.pos _)).le) ?_
    apply Eventually.of_forall
    intro n
    simp only [Function.comp_apply]
    rcases le_total (x n) (y n) with e|e
    · rw [min_eq_left e]
      exact (mul_le_of_le_one_right (cf.pos _).le (cg.lt _).le).trans (le_add_of_nonneg_right (cg.pos _).le)
    · rw [min_eq_right e]
      exact (mul_le_of_le_one_left (cg.pos _).le (cf.lt _).le).trans (le_add_of_nonneg_left (cf.pos _).le)
end RT
