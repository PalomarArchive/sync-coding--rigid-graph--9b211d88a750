module

public import RandomThresholds.Bounds

@[expose] public section

noncomputable section
namespace RT
open Filter Topology Real
variable {p : ℕ → ℝ}

theorem graph_rigidity_from_pair (hp : Valid p)
    (ha0 : Approx (fun n => law false n (p n) Asym) (fun n => A (z p n - L n)))
    (hu0 : Approx (fun n => law false n (p n) Core) (fun n => F (z p n - K n) + p n^(n.choose 2))) :
    Approx (fun n => law false n (p n) Rigid) (fun n => F (z p n - K n)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have δ : 0 < ε/5 := by positivity
  obtain ⟨M,hM⟩ := near_one curveA.top δ
  obtain ⟨B,hB⟩ := near_zero curveF.bot δ
  filter_upwards [ha0.close δ,hu0.close δ,ll_top.eventually (eventually_ge_atTop (M-B)),
    eventually_ge_atTop 2] with n ha hu hl hn
  rw [Real.dist_eq,sub_zero,abs_lt]
  change M-B ≤ log (L n) at hl
  have b := graph_bounds hn (hp.closed n)
  rcases le_total M (z p n - L n) with e|e
  · have a := hM _ e
    constructor <;> linarith only [ha.1,hu.1,hu.2,a,b.low,b.snd,he]
  · have f := hB (z p n - K n) (by unfold K; linarith)
    constructor <;> linarith only [f,b.nn,b.snd,hu.2,he]

lemma product_bounds {v w : ℝ} (v0 : 0 < v) (v1 : v ≤ 1) (w0 : 0 < w) (w1 : w ≤ 1) :
    v+w-1 ≤ v*w ∧ v*w ≤ v ∧ v*w ≤ w :=
  ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr v1) (sub_nonneg.mpr w1)],
    mul_le_of_le_one_right v0.le w1, mul_le_of_le_one_left w0.le v1⟩

lemma sparse_comparison {a u r f b d c ε : ℝ} (hr : Bounds a u r) (he : 0 < ε)
    (ha : -ε/6 < a-c) (hu : -(ε/6) < u-f*d ∧ u-f*d < ε/6)
    (hf : 0 < f) (hf' : f ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1) (hb1 : 1-ε/6 < b) (hd1 : 1-ε/6 < d)
    (hc : 1-ε/6 < c ∨ f < ε/6) : -ε < r-f*b ∧ r-f*b < ε := by
  obtain ⟨l,m,_⟩ := product_bounds hf hf' hb hb'
  obtain ⟨s,t,_⟩ := product_bounds hf hf' hd hd'
  constructor
  · rcases hc with h|h
    · linarith only [he,hr.low,h,ha,hu.1,s,hd1,m]
    · linarith only [he,hr.nn,h,m]
  · linarith only [he,hr.snd,hu.2,t,l,hb1]

lemma dense_comparison {a u r f b d ε : ℝ} (hr : Bounds a u r) (he : 0 < ε)
    (ha : -(ε/6) < a-b ∧ a-b < ε/6) (hu : -(ε/6) < u-f*d)
    (hf : 0 < f) (hf' : f ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1) (hf1 : 1-ε/6 < f)
    (hc : 1-ε/6 < d ∨ b < ε/6) : -ε < r-f*b ∧ r-f*b < ε := by
  obtain ⟨l,_,m⟩ := product_bounds hf hf' hb hb'
  obtain ⟨s,_,_⟩ := product_bounds hf hf' hd hd'
  constructor
  · rcases hc with h|h
    · linarith only [he,hr.low,h,ha.1,hu,s,hf1,m]
    · linarith only [he,hr.nn,h,m]
  · linarith only [he,hr.fst,ha.2,l,hf1]

theorem digraph_rigidity_from_pair (hp : Valid p)
    (ha0 : Approx (fun n => law true n (p n) Asym) (fun n => A (2*z p n - L n)))
    (hu0 : Approx (fun n => law true n (p n) Core) (fun n => F (x p n) * Dcore (t p n))) :
    Approx (fun n => law true n (p n) Rigid) (fun n => F (x p n) * A (y p n)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have δ : 0 < ε/6 := by positivity
  obtain ⟨M,hM⟩ := near_one curveA.top δ
  obtain ⟨B,hB⟩ := near_zero curveF.bot δ
  obtain ⟨T,hT⟩ := near_one dc_top δ
  obtain ⟨J,hJ⟩ := near_zero curveA.bot δ
  obtain ⟨W,hW⟩ := near_one curveF.top δ
  filter_upwards [ha0.close δ,hu0.close δ,ll_top.eventually (eventually_ge_atTop (M-B)),
    eventual_gap M, eventual_gap W, log_top.eventually (eventually_ge_atTop (2*T-J)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*T))]
      with n ha hu hl hm hw hj ht
  rw [Real.dist_eq,sub_zero,abs_lt]
  change M-B ≤ log (L n) at hl
  change 2*T-J ≤ L n at hj
  change 2*T ≤ (n:ℝ) at ht
  have nn : 0 ≤ t p n := mul_nonneg (by positivity) (sub_nonneg.mpr (hp.closed n).2)
  have b := law_bounds true n (hp.closed n)
  rcases le_total (p n) (1-p n) with e|e
  · have hn := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) n)
    have hy : (n:ℝ) ≤ 2*t p n := by unfold t; linarith
    apply sparse_comparison b he (c := A (2*z p n - L n)) (by linarith only [ha.1]) hu
      (curveF.pos _) (curveF.lt _).le (curveA.pos _) (curveA.lt _).le
      (dc_pos _) (dc_le nn) (hM _ (by unfold y; linarith only [hm.2,hy]))
      (hT _ (by linarith only [ht,hy]))
    rcases le_total M (2*z p n - L n) with h'|h'
    · exact Or.inl (hM _ h')
    · right; apply hB
      unfold z at h'
      rw [min_eq_left e] at h'
      unfold x K
      linarith only [hl,h']
  · have hn := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) n)
    have eq : 2*z p n - L n = y p n := by unfold z y t; rw [min_eq_right e]
    rw [eq] at ha
    apply dense_comparison b he ha hu.1 (curveF.pos _) (curveF.lt _).le
      (curveA.pos _) (curveA.lt _).le (dc_pos _) (dc_le nn)
      (hW _ (by unfold x; linarith only [hn,hw.1]))
    rcases le_total T (t p n) with h'|h'
    · exact Or.inl (hT _ h')
    · exact Or.inr (hJ _ (by unfold y; linarith only [hj,h']))

theorem graph_rigidity (hp : Valid p) (h : Marginals p) :
    Approx (fun n => law false n (p n) Rigid) (fun n => F (z p n - K n)) :=
  graph_rigidity_from_pair hp h.ga h.gu

theorem digraph_rigidity (hp : Valid p) (h : Marginals p) :
    Approx (fun n => law true n (p n) Rigid) (fun n => F (x p n) * A (y p n)) :=
  digraph_rigidity_from_pair hp h.da h.du

theorem formulas_of_marginals (hp : Valid p) (h : Marginals p) : Formulas p :=
  ⟨h,graph_rigidity hp h,digraph_rigidity hp h⟩

theorem main_iff : MainTheorem ↔ ∀ p, Valid p → Marginals p :=
  ⟨fun h p hp => (h p hp).toMarginals, fun h p hp => formulas_of_marginals hp (h p hp)⟩
end RT
