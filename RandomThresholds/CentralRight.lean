module

public import RandomThresholds.RetractionTests

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n B : ℕ} {p : ℝ}

lemma high_map_bound (hp : p ∈ Set.Icc (0:ℝ) 1) (half : 1/2 ≤ p)
    (hb : 1 ≤ (B:ℝ)) (hn : 100*(B:ℝ) ≤ n) (hd : 24*(B:ℝ)^2*L n ≤ n*(1-p))
    (f : Fin n → Fin n) (hi : Idempotent f) (hf : FiberLimit f B) :
    prob (edges false n) p (fun u => Pres (net false u) f) ≤
      exp (-(2*L n+L n)*(moved f).card) := by
  have hq := sub_nonneg.mpr hp.2
  have e : p*(1-p) ∈ Set.Icc (0:ℝ) 1 := ⟨mul_nonneg hp.1 hq,
    (mul_le_of_le_one_right hp.1 (sub_le_self _ hp.1)).trans hp.2⟩
  apply (targetTests_bound f hp).trans
  apply (pow_absent e _).trans
  rw [exp_le_exp]
  have a := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (moved f).card)
  have g := mul_le_mul_of_nonneg_right (targetTests_lower hi hf hn hb) hq
  have c : 0 < (B:ℝ) := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < (B:ℝ)^2 by positivity)
  have h := mul_le_mul_of_nonneg_right half
    (show 0 ≤ (B:ℝ)^2*(1-p)*(targetTests f).card by positivity)
  linarith only [a,g,h]

def geoError (n : ℕ) := exp (-L n)/(1-exp (-L n))

lemma geoError_zero : Tendsto geoError atTop (𝓝 0) := geom_tail log_top

lemma retraction_bound (hn : 1 < n) (hl : 1 ≤ L n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (A : Finset (Edge n) → Prop)
    (h : ∀ f : Fin n → Fin n, Idempotent f → f ≠ id →
      prob (edges false n) p (fun u => A u ∧ Pres (net false u) f) ≤
        exp (-(2*L n+L n)*(moved f).card)) :
    prob (edges false n) p (fun u => A u ∧ ¬ Core (net false u)) ≤ geoError n := by
  apply map_union_bound hn hp _
    (fun f u => Idempotent f ∧ A u ∧ Pres (net false u) f) _ (by linarith : 0 < L n)
  · intro f ne
    by_cases e : Idempotent f
    · simpa only [e,true_and] using h f e ne
    · simp [e,prob,avg,ind,(exp_pos _).le]
  · rintro u _ ⟨a,c⟩
    obtain ⟨f,pf,hi,ne⟩ := not_not.mp (mt core_iff_no_retraction.mpr c)
    exact ⟨f,ne,hi,a,pf⟩

lemma core_failure_bound (hp : p ∈ Set.Icc (0:ℝ) 1)
    (A : Finset (Edge n) → Prop) {v w : ℝ}
    (ha : prob (edges false n) p (fun u => ¬ A u) ≤ v)
    (hb : prob (edges false n) p (fun u => A u ∧ ¬ Core (net false u)) ≤ w) :
    1-(v+w) ≤ law false n p Core := by
  have e : prob (edges false n) p (fun u => ¬ Core (net false u)) ≤ v+w := by
    apply le_trans _ (add_le_add ha hb)
    apply le_trans _ (prob_or_le _ hp _ _)
    exact prob_mono _ _ hp fun _ _ h => or_iff_not_imp_left.mpr fun a => ⟨not_not.mp a,h⟩
  rw [prob_not _ _ (fun u => Core (net false u))] at e
  unfold law
  linarith only [e]

theorem central_right_bound (hp : p ∈ Set.Icc (0:ℝ) 1) (half : 1/2 ≤ p)
    (hn : 1 < n) (hl : 1 ≤ L n) (hb : 1 ≤ (cliqueCap n:ℝ))
    (hc : 100*(cliqueCap n:ℝ) ≤ n) (hd : 24*(cliqueCap n:ℝ)^2*L n ≤ n*(1-p)) :
    1-(exp (-L n)+geoError n) ≤ law false n p Core := by
  let B := cliqueCap n
  apply core_failure_bound hp (fun u => CliqueLimit (Comp (net false u)) B)
  · change law false n p (fun R => ¬CliqueLimit (Comp R) B) ≤ _
    rw [law_comp p false (fun R => ¬CliqueLimit R B)]
    exact clique_cap_tail ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩ (by linarith) (by omega) hl
  · apply retraction_bound hn hl hp
    intro f hi _
    by_cases a : FiberLimit f B
    · apply le_trans _ (high_map_bound hp half hb hc hd f hi a)
      exact prob_mono _ _ hp fun _ _ h => h.2
    · have e (u : Finset (Edge n)) : ¬(CliqueLimit (Comp (net false u)) B ∧ Pres (net false u) f) :=
        fun h => a (fiber_limit net_loop h.2 h.1)
      simp [prob,avg,ind,e,(exp_pos _).le]

theorem central_right {q : ℕ → ℝ} (hp : Valid q)
    (h : ∀ᶠ n in atTop, 1/2 ≤ q n ∧ L n^4 ≤ n*(1-q n)) :
    Tendsto (fun n => law false n (q n) Core) atTop (𝓝 1) := by
  have e := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_exp_neg_atTop_nhds_zero.comp log_top).add geoError_zero)
  rw [add_zero,sub_zero] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' e tendsto_const_nhds ?_
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).2)
  filter_upwards [central_numbers,h] with n a b
  obtain ⟨hn,hl,hb,hc,hd⟩ := a
  apply central_right_bound (hp.closed n) b.1 hn hl hb hc
  apply le_trans _ (hd.trans b.2)
  have : 0 ≤ L n := by linarith
  gcongr
  norm_num
end RT
