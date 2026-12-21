module

public import RandomThresholds.LowerTail

@[expose] public section
noncomputable section
namespace RT
open Real Filter Finset Topology
open scoped Classical

/-- A real sequence has a subsequence with an extended real limit. A cofinal
    reindexing suffices, so no strict monotonicity is needed. -/
lemma scale_subseq (x : ℕ → ℝ) :
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
      (Tendsto (x ∘ u) atTop atBot ∨ Tendsto (x ∘ u) atTop atTop ∨
      ∃ c, Tendsto (x ∘ u) atTop (𝓝 c)) := by
  by_cases low : ∀ k : ℕ, ∃ i ≥ k, x i ≤ -(k : ℝ)
  · choose u hu hx using low
    refine ⟨u,tendsto_atTop_mono hu tendsto_id,Or.inl ?_⟩
    exact tendsto_atBot_mono hx (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  by_cases high : ∀ k : ℕ, ∃ i ≥ k, (k : ℝ) ≤ x i
  · choose u hu hx using high
    exact ⟨u,tendsto_atTop_mono hu tendsto_id,Or.inr (Or.inl
      (tendsto_atTop_mono hx tendsto_natCast_atTop_atTop))⟩
  push Not at low high
  obtain ⟨a,ha⟩ := low
  obtain ⟨b,hb⟩ := high
  let y := fun i : ℕ => x (i+(a+b))
  have hy : ∀ i, y i ∈ Set.Icc (-(a:ℝ)) b :=
    fun i => ⟨(ha _ (by omega : a ≤ i+(a+b))).le,(hb _ (by omega : b ≤ i+(a+b))).le⟩
  obtain ⟨c,_,v,hv,ht⟩ := isCompact_Icc.tendsto_subseq hy
  exact ⟨fun i => v i+(a+b), (tendsto_add_atTop_nat (a+b)).comp hv.tendsto_atTop,
    Or.inr (Or.inr ⟨c,ht⟩)⟩

/-- Pad a cofinal sequence by any full sequence with the same limiting scale. -/
lemma pad_scale {X : ℕ → ℝ → ℝ} {p q : ℕ → ℝ} (hp : Valid p) (hq : Valid q)
    {l : Filter ℝ} (u : ℕ → ℕ) (hu : Tendsto (fun i => X (u i) (p (u i))) atTop l)
    (hv : Tendsto (fun i => X i (q i)) atTop l) :
    ∃ v, Valid v ∧ (∀ i, v (u i) = p (u i)) ∧ Tendsto (fun i => X i (v i)) atTop l := by
  let v := fun n => if n ∈ Set.range u then p n else q n
  refine ⟨v,fun n => ?_,fun i => by simp [v],?_⟩
  · dsimp [v]; split
    · exact hp n
    · exact hq n
  · apply tendsto_def.mpr
    intro S hS
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually (eventually_mem_set.mpr hS))
    let M := ∑ i ∈ range N, u i
    filter_upwards [eventually_gt_atTop M,hv.eventually (eventually_mem_set.mpr hS)] with n hn hh
    by_cases g : n ∈ Set.range u
    · obtain ⟨i,rfl⟩ := g
      have le : N ≤ i := by
        by_contra! bad
        exact not_le_of_gt hn (single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (mem_range.mpr bad))
      simpa [v] using hN i le
    · change X n (v n) ∈ S
      simpa only [v,ite_eq_right g] using hh

/-- If an error vanishes at both ends and at every finite offset for all
    admissible sequences, it vanishes without a limit assumption on the offset. -/
theorem reassemble (X f : ℕ → ℝ → ℝ)
    (realize : ∀ l : Filter ℝ, (l = atBot ∨ l = atTop ∨ ∃ c, l = 𝓝 c) →
      ∃ q, Valid q ∧ Tendsto (fun n => X n (q n)) atTop l)
    (left : ∀ p, Valid p → Tendsto (fun n => X n (p n)) atTop atBot →
      Tendsto (fun n => f n (p n)) atTop (𝓝 0))
    (right : ∀ p, Valid p → Tendsto (fun n => X n (p n)) atTop atTop →
      Tendsto (fun n => f n (p n)) atTop (𝓝 0))
    (mid : ∀ p, Valid p → ∀ c, Tendsto (fun n => X n (p n)) atTop (𝓝 c) →
      Tendsto (fun n => f n (p n)) atTop (𝓝 0))
    {p : ℕ → ℝ} (hp : Valid p) : Tendsto (fun n => f n (p n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  by_contra h
  have bad : ∃ᶠ n in atTop, ¬ dist (f n (p n)) 0 < ε := not_eventually.mp h
  choose u hu hbad using frequently_atTop.mp bad
  obtain ⟨v,hv,hv'⟩ := scale_subseq (fun i => X (u i) (p (u i)))
  have up : Tendsto (u ∘ v) atTop atTop := (tendsto_atTop_mono hu tendsto_id).comp hv
  have run (l : Filter ℝ) (hl : l = atBot ∨ l = atTop ∨ ∃ c, l = 𝓝 c)
      (e : Tendsto (fun i => X ((u ∘ v) i) (p ((u ∘ v) i))) atTop l) : False := by
    obtain ⟨q,hq,hx⟩ := realize l hl
    obtain ⟨w,hw,heq,hscale⟩ := pad_scale hp hq (u ∘ v) e hx
    have ht : Tendsto (fun n => f n (w n)) atTop (𝓝 0) := by
      rcases hl with rfl | rfl | ⟨c,rfl⟩
      · exact left w hw hscale
      · exact right w hw hscale
      · exact mid w hw c hscale
    obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp (ht.comp up) ε he).exists
    simp only [Function.comp_apply] at hi
    have eq : w (u (v i)) = p (u (v i)) := heq i
    rw [eq] at hi
    exact hbad _ hi
  rcases hv' with e|e|⟨c,e⟩
  · exact run atBot (.inl rfl) e
  · exact run atTop (.inr (.inl rfl)) e
  · exact run (𝓝 c) (.inr (.inr ⟨c,rfl⟩)) e

lemma realize_scaled {g h : ℕ → ℝ} (hg : Tendsto g atTop atTop)
    (hh : Tendsto (fun n => h n - g n) atTop atTop)
    (l : Filter ℝ) (hl : l = atBot ∨ l = atTop ∨ ∃ c, l = 𝓝 c) :
    ∃ p, Valid p ∧ Tendsto (fun n => h n*p n - g n) atTop l := by
  have aux (f : ℕ → ℝ) (hf : Tendsto f atTop l)
      (he : ∀ᶠ n in atTop, 0 < g n + f n ∧ g n + f n < h n) :
      ∃ p, Valid p ∧ Tendsto (fun n => h n*p n - g n) atTop l := by
    let p := fun n => if 0 < g n + f n ∧ g n + f n < h n then (g n + f n)/h n else (1:ℝ)/2
    refine ⟨p,?_,hf.congr' ?_⟩
    · intro n
      dsimp [p]
      split
      · rename_i e
        have pos := e.1.trans e.2
        exact ⟨div_pos e.1 pos,(div_lt_one pos).mpr e.2⟩
      · norm_num
    · filter_upwards [he] with n hn
      simp [p,hn,mul_div_cancel₀ _ (hn.1.trans hn.2).ne']
  rcases hl with rfl|rfl|⟨c,rfl⟩
  · apply aux (fun n => -(g n * (1/2)))
      (tendsto_neg_atTop_atBot.comp (hg.atTop_mul_const (by norm_num : (0:ℝ)<1/2)))
    filter_upwards [hg.eventually (eventually_gt_atTop 0),
      hh.eventually (eventually_gt_atTop 0)] with n hn he
    change 0 < h n - g n at he
    constructor <;> linarith
  · apply aux _ (hh.atTop_mul_const (by norm_num : (0:ℝ)<1/2))
    filter_upwards [hg.eventually (eventually_gt_atTop 0),
      hh.eventually (eventually_gt_atTop 0)] with n hn he
    change 0 < h n - g n at he
    constructor <;> linarith
  · apply aux (fun _ => c) tendsto_const_nhds
    filter_upwards [hg.eventually (eventually_gt_atTop (-c)),
      hh.eventually (eventually_gt_atTop c)] with n hn he
    change c < h n - g n at he
    constructor <;> linarith

lemma shift_realize (d : Bool) (l : Filter ℝ) (hl : l = atBot ∨ l = atTop ∨ ∃ c, l = 𝓝 c) :
    ∃ p, Valid p ∧ Tendsto (shift d p) atTop l := by
  apply realize_scaled (h := fun n => (b d:ℝ)*n) log_top _ l hl
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventual_gap a] with n hn
  have e : (1:ℝ) ≤ b d := by cases d <;> norm_num [b]
  linarith only [hn.2,mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) n)]
end RT
