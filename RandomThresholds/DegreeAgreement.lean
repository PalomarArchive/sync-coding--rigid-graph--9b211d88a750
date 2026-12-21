module

public import RandomThresholds.LocalTests

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℕ → ℝ} {d : Bool}

lemma law_whp_mono (hp : Valid p) {P Q : ∀ n, Network (Fin n) → Prop}
    (a : Tendsto (fun n => law d n (p n) (P n)) atTop (𝓝 1))
    (h : ∀ n R, Loopless R → P n R → Q n R) :
    Tendsto (fun n => law d n (p n) (Q n)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' a tendsto_const_nhds
    (Eventually.of_forall fun n => prob_mono _ _ (hp.closed n) (fun _ _ => h n _ net_loop))
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).2)

lemma law_whp_and (hp : Valid p) {P Q : ∀ n, Network (Fin n) → Prop}
    (a : Tendsto (fun n => law d n (p n) (P n)) atTop (𝓝 1))
    (b : Tendsto (fun n => law d n (p n) (Q n)) atTop (𝓝 1)) :
    Tendsto (fun n => law d n (p n) (fun R => P n R ∧ Q n R)) atTop (𝓝 1) := by
  have g := (a.add b).sub (tendsto_const_nhds (x := (1:ℝ)))
  rw [add_sub_cancel_right] at g
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' g tendsto_const_nhds
    (Eventually.of_forall fun n => prob_and_ge _ _ (hp.closed n) _ _)
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).2)

lemma law_whp_of_failure {P : ∀ n, Network (Fin n) → Prop}
    (h : Tendsto (fun n => law d n (p n) (fun R => ¬P n R)) atTop (𝓝 0)) :
    Tendsto (fun n => law d n (p n) (P n)) atTop (𝓝 1) := by
  have a := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_zero] at a
  simpa only [law,prob_not,sub_sub_cancel] using a

theorem dense_digraph_degree_test (hp : Valid p) (hd : ∀ᶠ n in atTop, 1/2 ≤ p n) :
    Tendsto (fun n => law true n (p n) (fun R => Core R ↔ NoBad R)) atTop (𝓝 1) := by
  have a := directed_dense_core hp hd
  have b := no_bad_uniform hp
  unfold Approx at a b
  have g := b.sub a
  rw [sub_self] at g
  apply law_whp_of_failure
  apply g.congr'
  apply Eventually.of_forall
  intro n
  dsimp only [law]
  rw [probability_disagreement (edges true n) (p n) (fun u => Core (net true u))
     (fun u => NoBad (net true u))]
  have ne (u : Finset (Edge n)) : ¬ (Core (net true u) ∧ ¬NoBad (net true u)) :=
    fun h => h.2 (noFold_noBad net_loop (core_noFold net_loop h.1))
  have e : prob (edges true n) (p n) (fun u => Core (net true u) ∧ ¬NoBad (net true u)) = 0 := by
    simp [prob,avg,ind,ne]
  rw [e]
  ring

theorem dense_underlying_degree (hp : Valid p) (hd : ∀ᶠ n in atTop, 1/2 ≤ p n) :
    Tendsto (fun n => law true n (p n) (fun R => TwoNeighbors (Under R))) atTop (𝓝 1) := by
  simp_rw [law_under]
  have g : Tendsto (leafShift false (underRate p)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (linear_above_K (by norm_num : (0:ℝ)<1/2))
    filter_upwards [hd] with n hn
    have l : 1/2 ≤ underRate p n := by unfold underRate; nlinarith [(hp n).2]
    simp only [leafShift,sizeMean,b,Bool.false_eq_true,ite_false,Nat.cast_one,one_mul]
    linarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) n)]
  simpa only [law,two_neighbors_net,underRate] using twoPlus_above hp.underRate g

theorem local_core_digraph (hp : Valid p) :
    Tendsto (fun n => law true n (p n) (fun R => Core R ↔ LocalCore R)) atTop (𝓝 1) := by
  apply clip_limit p halfRate (fun n r => law true n r (fun R => Core R ↔ LocalCore R))
  · have h := hp.min half_valid
    apply law_whp_mono h (underlying_degree_test h (Eventually.of_forall fun _ => min_le_right _ _))
    intro n R loop e
    exact ⟨fun c => ⟨e.mp c,noFold_noBad loop (core_noFold loop c)⟩,fun g => e.mpr g.1⟩
  · have h := hp.max half_valid
    have hd : ∀ᶠ n in atTop, 1/2 ≤ (p ⊔ halfRate) n :=
      Eventually.of_forall fun _ => le_max_right _ _
    apply law_whp_mono h (law_whp_and h (dense_digraph_degree_test h hd)
      (dense_underlying_degree h hd))
    intro n R _ e
    exact ⟨fun c => ⟨e.2,e.1.mp c⟩,fun g => e.1.mpr g.2⟩

theorem local_core_test (d : Bool) (hp : Valid p) :
    Tendsto (fun n => law d n (p n) (fun R => Core R ↔ LocalCore R)) atTop (𝓝 1) := by
  cases d
  · simpa only [law,local_core_graph] using graph_core_degree_test hp
  · exact local_core_digraph hp
end RT
