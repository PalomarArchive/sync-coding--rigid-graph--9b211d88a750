module

public import RandomThresholds.UnderlyingScale

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

def GraphCoreLaw (p : ℕ → ℝ) :=
  Approx (fun n => law false n (p n) Core) (fun n => F (z p n - K n) + p n^(n.choose 2))

def DirectedCoreLaw (p : ℕ → ℝ) :=
  Approx (fun n => law true n (p n) Core) (fun n => F (x p n) * Dcore (t p n))

variable {p : ℕ → ℝ}

lemma GraphCoreLaw.lower (h : GraphCoreLaw p) (hp : Valid p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, F (z p n - K n) - ε ≤ law false n (p n) Core := by
  unfold GraphCoreLaw at h
  filter_upwards [h.close he] with n hn
  linarith only [hn.1,pow_nonneg (hp n).1.le (n.choose 2)]

lemma GraphCoreLaw.above (h : GraphCoreLaw p) (hp : Valid p)
    (hs : Tendsto (fun n => z p n - K n) atTop atTop) :
    Tendsto (fun n => law false n (p n) Core) atTop (𝓝 1) := by
  unfold GraphCoreLaw Approx at h
  have a := h.add (curveF.top.comp hs)
  rw [zero_add] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a tendsto_const_nhds ?_
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).2)
  apply Eventually.of_forall
  intro n
  simp only [Function.comp_apply]
  linarith only [pow_nonneg (hp n).1.le (n.choose 2)]

lemma under_z (hp : Valid p) (hs : ∀ᶠ n in atTop, p n ≤ 1/2) :
    Approx (fun n => F (z (underRate p) n - K n)) (fun n => F (x p n)) := by
  have e := under_curve hp
  unfold Approx at *
  have a := curveF.top.comp (linear_above_K (by norm_num : (0:ℝ)<1/4))
  have g := (e.add a).sub (tendsto_const_nhds (x := (1:ℝ)))
  rw [zero_add,sub_self] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' g e ?_ ?_
  · filter_upwards [hs] with n hn
    simp only [z,leafShift,sizeMean,b,Bool.false_eq_true,ite_false,Nat.cast_one,one_mul,
      Function.comp_apply]
    rcases le_total (underRate p n) (1-underRate p n) with h|h
    · rw [min_eq_left h]
      linarith only [curveF.lt (1/4*n-K n)]
    · rw [min_eq_right h]
      have ge : 1/4 ≤ 1-underRate p n := by unfold underRate; nlinarith
      have a := curveF.mono (show 1/4*n-K n ≤ n*(1-underRate p n)-K n by
        linarith only [mul_le_mul_of_nonneg_left ge (Nat.cast_nonneg (α := ℝ) n)])
      linarith only [a,curveF.lt (n*underRate p n-K n)]
  · apply Eventually.of_forall
    intro n
    apply sub_le_sub _ (le_refl _)
    apply curveF.mono
    simp only [z,leafShift,sizeMean,b,Bool.false_eq_true,ite_false,Nat.cast_one,one_mul]
    gcongr
    exact min_le_left _ _

theorem digraph_sparse_of_under (hp : Valid p) (hs : ∀ᶠ n in atTop, p n ≤ 1/2)
    (hg : GraphCoreLaw (underRate p)) :
    Approx (fun n => law true n (p n) Core) (fun n => F (x p n)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have a := half_pos he
  filter_upwards [hg.lower hp.underRate a,(under_z hp hs).close a,
    digraph_upper_sparse hp a] with n h1 h2 h3
  have e : law false n (underRate p n) Core ≤ law true n (p n) Core :=
    (core_transfer n (hp.closed n)).1
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith only [h1,h2.1,e,h3,he]

lemma dc_sparse (hs : ∀ᶠ n in atTop, p n ≤ 1/2) : Tendsto (fun n => Dcore (t p n)) atTop (𝓝 1) := by
  apply dc_top.comp
  apply tendsto_atTop_mono' _ _ ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    (by norm_num : (0:ℝ)<1/2))
  filter_upwards [hs] with n hn
  exact mul_le_mul_of_nonneg_left (by linarith : 1/2 ≤ 1-p n) (Nat.cast_nonneg _)

lemma bounded_product {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Set.Icc (0:ℝ) 1)
    (hb : Tendsto b atTop (𝓝 1)) : Approx a (fun n => a n * b n) := by
  have e := (tendsto_const_nhds (x := (1:ℝ))).sub hb
  rw [sub_self] at e
  have g := e.abs
  rw [abs_zero] at g
  have l := g.neg
  rw [neg_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l g ?_ ?_
  all_goals
    apply Eventually.of_forall
    intro n
    have m : |a n * (1-b n)| ≤ |1-b n| := by
      rw [abs_mul,abs_of_nonneg (ha n).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (ha n).2
    rw [mul_sub,mul_one,abs_le] at m
  · exact m.1
  · exact m.2

lemma Approx.chain {a b c : ℕ → ℝ} (h : Approx a b) (g : Approx b c) : Approx a c := by
  unfold Approx at *
  have e := h.add g
  rw [add_zero] at e
  exact e.congr' (Eventually.of_forall fun n => by dsimp; ring)

theorem directed_left (hp : Valid p) (hs : ∀ᶠ n in atTop, p n ≤ 1/2)
    (hg : GraphCoreLaw (underRate p)) : DirectedCoreLaw p :=
  (digraph_sparse_of_under hp hs hg).chain
    (bounded_product (fun _ => ⟨(curveF.pos _).le,(curveF.lt _).le⟩) (dc_sparse hs))
end RT
