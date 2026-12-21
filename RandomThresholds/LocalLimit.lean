module

public import RandomThresholds.LocalPatterns

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

def LocallySparse {n : ℕ} (u : Finset (Edge n)) :=
  ∀ U : Finset (Fin n), U.card ≤ 5 → ∀ T ⊆ U, T.card ≤ 2 →
    (∀ i ∈ T, lowAt u i) → (u ∩ inside U).card + T.card ≤ U.card

lemma localCost_zero : Tendsto localCost atTop (𝓝 0) := by
  have e := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 24).comp
    (log_top.atTop_div_const (by norm_num : (0:ℝ)<5))).const_mul (2^10 * 5^24 * exp 200)
  rw [mul_zero] at e
  apply e.congr'
  apply Eventually.of_forall
  intro n
  simp only [localCost,Function.comp_apply,sub_eq_add_neg,exp_add]
  ring

theorem local_bound {n : ℕ} {p : ℝ} (hn : 0 < n) (hl : 1 ≤ L n)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : Band n p) :
    prob (edges false n) p (fun u => ¬LocallySparse u) ≤ 6*(2^5*localCost n) := by
  have e := cover_bound (edges false n) hp (range 6) (fun u => ¬ LocallySparse u)
    localFailure (2^5*localCost n) (by
      intro u _ g
      unfold LocallySparse at g
      push Not at g
      obtain ⟨U,hU,T,ht,ct,h,e⟩ := g
      exact ⟨U.card,mem_range.mpr (by omega),U,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
        T,mem_powerset.mpr ht,ct,h,e⟩)
    (fun _ h => local_failure_bound hn hl hp hs (by rw [mem_range] at h;omega))
  simpa only [card_range,Nat.cast_ofNat] using e

theorem local_failure_zero {p : ℕ → ℝ} (hp : Valid p) (hs : ∀ᶠ n in atTop, Band n (p n)) :
    Tendsto (fun n => prob (edges false n) (p n) (fun u => ¬ LocallySparse u)) atTop (𝓝 0) := by
  have e := (localCost_zero.const_mul (2^5)).const_mul 6
  rw [mul_zero,mul_zero] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  filter_upwards [eventually_gt_atTop 0,log_top.eventually (eventually_ge_atTop 1),hs] with n hn hl h
  exact local_bound hn hl (hp.closed n) h

variable {n : ℕ} {u : Finset (Edge n)}

theorem local_clique (h : LocallySparse u) : CliqueLimit (net false u) 3 := by
  intro S hs
  by_contra! e
  obtain ⟨U,hu,g⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
  have a := h U (by omega) ∅ (empty_subset _) (by simp) (by simp)
  rw [inter_eq_right.mpr (clique_iff.mp (hs.sub hu)),inside_card,g] at a
  norm_num [Nat.choose] at a
end RT
