module

public import RandomThresholds.Agreement

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {p : ℕ → ℝ} {n : ℕ}

def TwoNeighbors (R : Network (Fin n)) := ∀ i, 2 ≤ (nbrs R i).card

lemma two_neighbors_net (u : Finset (Edge n)) :
    TwoNeighbors (net false u) ↔ twoPlus false u := by
  simp only [TwoNeighbors,twoPlus,nbrs_hits]

lemma under_core_sparse (hp : Valid p) (hs : ∀ᶠ n in atTop, p n ≤ 1/2) :
    Approx (fun n => law false n (underRate p n) Core) (fun n => F (x p n)) := by
  have hv := hp.underRate
  have half : Tendsto (t (underRate p)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      (by norm_num : (0:ℝ)<1/4))
    filter_upwards [hs] with n hn
    exact mul_le_mul_of_nonneg_left (by unfold underRate; nlinarith : 1/4 ≤ 1-underRate p n)
      (Nat.cast_nonneg _)
  exact (core_graph_approx hv (marginals hv) (square_large half)).chain (under_z hp hs)

lemma agreement_of_implication (d : Bool) (_hp : Valid p)
    (P Q : ∀ n, Network (Fin n) → Prop) (e : ∀ n R, P n R → Q n R)
    {a : ℕ → ℝ} (l : Approx (fun n => law d n (p n) (P n)) a)
    (r : Approx (fun n => law d n (p n) (Q n)) a) :
    Tendsto (fun n => law d n (p n) (fun R => ¬(P n R ↔ Q n R))) atTop (𝓝 0) := by
  unfold Approx at l r
  have g := r.sub l
  rw [sub_self] at g
  apply g.congr'
  apply Eventually.of_forall
  intro n
  have b (u : Finset (Edge n)) : ¬(P n (net d u) ∧ ¬Q n (net d u)) :=
    fun h => h.2 (e _ _ h.1)
  have h := probability_disagreement (edges d n) (p n) (fun u => P n (net d u)) (fun u => Q n (net d u))
  have z : prob (edges d n) (p n) (fun u => P n (net d u) ∧ ¬Q n (net d u)) = 0 := by
    simp [prob,avg,ind,b]
  rw [z,mul_zero,add_zero] at h
  dsimp only [law]
  rw [h]
  ring

theorem underlying_core_test (hp : Valid p) (hs : ∀ᶠ n in atTop, p n ≤ 1/2) :
    Tendsto (fun n => law true n (p n) (fun R => ¬(Core (Under R) ↔ Core R))) atTop (𝓝 0) := by
  apply agreement_of_implication true hp (fun _ R => Core (Under R)) (fun _ => Core)
    (fun _ _ => core_of_under) _ (core_digraph_sparse (marginals hp) hs)
  simp_rw [law_under]
  exact under_core_sparse hp hs

theorem underlying_degree_test (hp : Valid p) (hs : ∀ᶠ n in atTop, p n ≤ 1/2) :
    Tendsto (fun n => law true n (p n) (fun R => Core R ↔ TwoNeighbors (Under R))) atTop (𝓝 1) := by
  have a := under_core_sparse hp hs
  have g := (twoPlus_uniform false hp.underRate).chain (under_curve hp)
  unfold Approx at a g
  have b := g.sub a
  rw [sub_self] at b
  have h : Tendsto (fun n => law false n (underRate p n) (fun R => ¬(Core R ↔ TwoNeighbors R)))
      atTop (𝓝 0) := by
    apply b.congr'
    filter_upwards [eventually_ge_atTop 3] with n hn
    have e := probability_disagreement (edges false n) (underRate p n)
      (fun u => Core (net false u)) (twoPlus false)
    have z : prob (edges false n) (underRate p n)
        (fun u => Core (net false u) ∧ ¬twoPlus false u) = 0 := by
      have neg (u : Finset (Edge n)) : ¬(Core (net false u) ∧ ¬twoPlus false u) :=
        fun h => h.2 (graph_core_twoPlus hn h.1)
      simp [prob,avg,ind,neg]
    rw [z,mul_zero,add_zero] at e
    unfold law
    simp only [two_neighbors_net]
    rw [e]; ring
  have l := (tendsto_const_nhds (x := (1:ℝ))).sub ((underlying_core_test hp hs).add h)
  rw [zero_add,sub_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).2)
  apply Eventually.of_forall
  intro n
  dsimp only [underRate]
  rw [← law_under]
  unfold law
  apply sub_le_comm.mp
  rw [← prob_not]
  apply le_trans _ (prob_or_le _ (hp.closed n) _ _)
  apply prob_mono _ _ (hp.closed n)
  intro u _ h
  dsimp only at h ⊢
  tauto
end RT
