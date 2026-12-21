module

public import RandomThresholds.SingleRetraction

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {c : ℝ} {p : ℕ → ℝ}

/-- A finite-prefix adjustment makes the sample parameter valid for every n. -/
def endpointRate (c : ℝ) (n : ℕ) := if 0 < c ∧ c < n then 1-c/n else 1/2

lemma endpoint_valid (c : ℝ) : Valid (endpointRate c) := by
  intro n
  unfold endpointRate
  split
  · rename_i h
    have a := h.1.trans h.2
    exact ⟨sub_pos.mpr ((div_lt_one a).mpr h.2),sub_lt_self _ (div_pos h.1 a)⟩
  · norm_num

lemma endpoint_eventual (hc : 0 < c) : ∀ᶠ n in atTop,
    endpointRate c n = 1-c/n ∧ t (endpointRate c) n = c ∧ 1/2 ≤ endpointRate c n := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (2*c))]
    with n hn
  change 2*c < (n:ℝ) at hn
  have a : 0 < (n:ℝ) := by linarith
  have g : endpointRate c n = 1-c/n := by
    rw [endpointRate,ite_eq_left (show 0<c ∧ c<n from ⟨hc,by linarith⟩)]
  have b : c/(n:ℝ) ≤ 1/2 := (div_le_iff₀ a).mpr (by linarith)
  rw [t,g,sub_sub_cancel,mul_div_cancel₀ _ a.ne']
  exact ⟨rfl,rfl,by linarith⟩

lemma endpoint_scale (hc : 0 < c) : Tendsto (t (endpointRate c)) atTop (𝓝 c) :=
  tendsto_const_nhds.congr' ((endpoint_eventual hc).mono fun _ h => h.2.1.symm)

theorem dense_sharp_bound :
    ∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧ slope s = 0 ∧
      (∀ p, Valid p → (∀ᶠ n in atTop, 1/2 ≤ p n) → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, Dcore s - ε < law true n (p n) Core) ∧
      Tendsto (fun n => law true n (endpointRate s n) Core) atTop (𝓝 (Dcore s)) := by
  obtain ⟨s,a,b,e,_,h⟩ := unique_minimum
  refine ⟨s,a,b,e,?_,dense_core_limit (endpoint_valid s) (endpoint_scale (by linarith))⟩
  intro p hp hd ε he
  filter_upwards [(directed_dense_core hp hd).close he] with n hn
  have l : Dcore s ≤ Dcore (t p n) := by
    by_cases g : t p n = s
    · rw [g]
    exact (h _ (mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr (hp n).2).le) g).le
  linarith only [l,hn.1]

theorem endpoint_example (hc : 0 < c) :
    Tendsto (fun n => law false n (endpointRate c n) Core) atTop (𝓝 0) ∧
    Tendsto (fun n => law true n (endpointRate c n) Core) atTop (𝓝 (Dcore c)) ∧
    ∀ d, Tendsto (fun n => law d n (endpointRate c n) Asym) atTop (𝓝 0) ∧
      Tendsto (fun n => law d n (endpointRate c n) Rigid) atTop (𝓝 0) := by
  have hp := endpoint_valid c
  have e := endpoint_eventual hc
  have hz : ∀ᶠ n in atTop, z (endpointRate c) n = c := by
    filter_upwards [e] with n hn
    rw [z,min_eq_right (show 1-endpointRate c n ≤ endpointRate c n by linarith only [hn.2.2])]
    exact hn.2.1
  have hw : Tendsto (w (endpointRate c)) atTop atTop := by
    apply ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hc).congr'
    filter_upwards [e] with n hn
    have a : (n:ℝ)*(1-endpointRate c n) = c := hn.2.1
    unfold w
    linarith only [congrArg (fun x : ℝ => (n:ℝ)*x) a]
  have zbot : Tendsto (fun n => z (endpointRate c) n - K n) atTop atBot := by
    apply ((tendsto_const_nhds (x := c)).add_atBot (tendsto_neg_atTop_atBot.comp K_top)).congr'
    filter_upwards [hz] with n hn
    simp [hn,sub_eq_add_neg]
  refine ⟨(graph_core_zero_criterion hp).mpr ⟨zbot,hw⟩,dense_core_limit hp (endpoint_scale hc),?_⟩
  intro d
  have shift : Tendsto (fun n => (b d:ℝ)*z (endpointRate c) n-L n) atTop atBot := by
    apply ((tendsto_const_nhds (x := (b d:ℝ)*c)).add_atBot (tendsto_neg_atTop_atBot.comp log_top)).congr'
    filter_upwards [hz] with n hn
    simp [hn,sub_eq_add_neg]
  have a := (asym_formula d hp).limit.mpr (curveA.bot.comp shift)
  exact ⟨a,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1)
    (Eventually.of_forall fun n => (law_bounds d n (hp.closed n)).fst)⟩
end RT
