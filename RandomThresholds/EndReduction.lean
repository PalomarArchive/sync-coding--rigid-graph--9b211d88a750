module

public import RandomThresholds.CentralConsequences

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {p q : ℕ → ℝ}

lemma graph_clip (h : GraphCoreLaw (p ⊓ q)) (g : GraphCoreLaw (p ⊔ q)) :
    GraphCoreLaw p :=
  clip_limit p q (fun n r => law false n r Core - graphCurve n r) h g

lemma graph_below_law (hp : Valid p) (h : Tendsto (fun n => z p n-K n) atTop atBot) :
    GraphCoreLaw p := by
  have g := graph_core_below hp h
  unfold Approx at g
  have e := g.sub (curveF.bot.comp h)
  rw [sub_zero] at e
  exact e.congr' (Eventually.of_forall fun n => by simp only [Function.comp_apply];ring)

def Band (n : ℕ) (r : ℝ) := 4*L n/5 ≤ n*r ∧ n*r ≤ L n^4
def thinCut (n : ℕ) := if 0 < 4*L n/5/n ∧ 4*L n/5/n < 1 then 4*L n/5/n else 1/2

lemma thin_valid : Valid thinCut := by
  intro n
  unfold thinCut
  split
  · assumption
  · norm_num

lemma thin_eventually : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)*thinCut n = 4*L n/5 ∧ thinCut n ≤ bulkCut n := by
  filter_upwards [eventually_gt_atTop 1,log_top.eventually (eventually_gt_atTop 1),bulk_eventually]
    with n hn h e
  have pos : 0 < (n:ℝ) := by positivity
  have l : 1 < L n := h
  have a : 4*L n/5/n ≤ bulkCut n := by
    rw [div_le_iff₀ pos,mul_comm (bulkCut n),e.2]
    have g : L n^1 ≤ L n^4 := pow_le_pow_right₀ l.le (by decide)
    rw [pow_one] at g
    linarith
  have b : 0 < 4*L n/5/n ∧ 4*L n/5/n < 1 :=
    ⟨by
        have : 0 < L n := by linarith
        positivity,by linarith only [a,e.1]⟩
  rw [thinCut,ite_eq_left b,mul_div_cancel₀ _ pos.ne']
  exact ⟨rfl,a⟩

lemma graph_thin_law (hp : Valid p) (h : ∀ᶠ n in atTop, min (p n) (1-p n) ≤ thinCut n) :
    GraphCoreLaw p := by
  apply graph_below_law hp
  apply tendsto_atBot_mono' _ _
    (tendsto_neg_atTop_atBot.comp (log_top.atTop_div_const (by norm_num : (0:ℝ)<5)))
  filter_upwards [h,thin_eventually,ll_top.eventually (eventually_ge_atTop 0)] with n hn e hl
  have a := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) n)
  simp only [z,K,Function.comp_apply]
  linarith only [a,e.1,show 0 ≤ log (L n) from hl]

def SparseRetractions : Prop := ∀ p, Valid p → (∀ᶠ n in atTop, Band n (p n)) →
  Tendsto (fun n => prob (edges false n) (p n) GraphResidual) atTop (𝓝 0)

def DenseRetractions : Prop := ∀ p, Valid p → (∀ᶠ n in atTop, Band n (1-p n)) →
  Tendsto (fun n => prob (edges false n) (p n) GraphResidual) atTop (𝓝 0)

theorem sparse_graph_of_band (h : SparseRetractions) (hp : Valid p)
    (g : ∀ᶠ n in atTop, p n ≤ bulkCut n) : GraphCoreLaw p := by
  apply graph_clip (q := thinCut)
  · apply graph_thin_law (hp.min thin_valid)
    exact Eventually.of_forall fun n => (min_le_left _ _).trans (min_le_right (p n) (thinCut n))
  · apply (graph_core_iff_residual (hp.max thin_valid)).mpr
    apply h _ (hp.max thin_valid)
    filter_upwards [g,thin_eventually,bulk_eventually] with n hp e a
    rw [Band,← e.1,← a.2]
    exact ⟨mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_left (max_le hp e.2) (Nat.cast_nonneg _)⟩

theorem dense_graph_of_band (h : DenseRetractions) (hp : Valid p)
    (g : ∀ᶠ n in atTop, denseCut n ≤ p n) : GraphCoreLaw p := by
  apply graph_clip (q := fun n => 1-thinCut n)
  · apply (graph_core_iff_residual (hp.min thin_valid.flip)).mpr
    apply h _ (hp.min thin_valid.flip)
    filter_upwards [g,thin_eventually,bulk_eventually] with n hp e a
    rw [Band,← e.1,← a.2]
    have l : min (p n) (1-thinCut n) ≤ 1-thinCut n := min_le_right _ _
    have r : 1-bulkCut n ≤ min (p n) (1-thinCut n) := le_min hp (sub_le_sub le_rfl e.2)
    exact ⟨mul_le_mul_of_nonneg_left (by change thinCut n ≤ 1 - min (p n) (1-thinCut n); linarith)
      (Nat.cast_nonneg _),mul_le_mul_of_nonneg_left
      (by change 1 - min (p n) (1-thinCut n) ≤ bulkCut n; linarith) (Nat.cast_nonneg _)⟩
  · apply graph_thin_law (hp.max thin_valid.flip)
    apply Eventually.of_forall
    intro n
    apply (min_le_right _ _).trans
    change 1-max (p n) (1-thinCut n) ≤ thinCut n
    linarith only [le_max_right (p n) (1-thinCut n)]

theorem graph_of_bands (hs : SparseRetractions) (hd : DenseRetractions)
    (hp : Valid p) : GraphCoreLaw p := by
  apply graph_clip (q := bulkCut)
  · exact sparse_graph_of_band hs (hp.min bulk_valid) (Eventually.of_forall fun _ => min_le_right _ _)
  apply graph_clip (q := denseCut)
  · apply central_graph_law ((hp.max bulk_valid).min denseCut_valid)
    filter_upwards [bulk_eventually] with n e
    rw [z,← e.2]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have a := e.1
    change bulkCut n ≤ min (min (max (p n) (bulkCut n)) (1-bulkCut n))
      (1-min (max (p n) (bulkCut n)) (1-bulkCut n))
    exact le_min (le_min (le_max_right _ _) (by linarith))
      (by linarith only [min_le_right (max (p n) (bulkCut n)) (1-bulkCut n)])
  · exact dense_graph_of_band hd ((hp.max bulk_valid).max denseCut_valid)
      (Eventually.of_forall fun _ => le_max_right _ _)

theorem main_iff_bands : MainTheorem ↔ SparseRetractions ∧ DenseRetractions := by
  constructor
  · intro h
    have e := main_iff_graph_residual.mp h
    exact ⟨fun p hp _ => e p hp,fun p hp _ => e p hp⟩
  · exact fun h => main_iff_graph.mpr fun _ hp => graph_of_bands h.1 h.2 hp
end RT
