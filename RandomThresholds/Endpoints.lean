module

public import RandomThresholds.Bounds

@[expose] public section

noncomputable section
namespace RT
open Finset Real Filter Topology
variable {n : ℕ} {p : ℝ}

lemma cover_bound {E I : Type*} (s : Finset E) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (S : Finset I) (A : Finset E → Prop) (B : I → Finset E → Prop) (v : ℝ)
    (cover : ∀ t, t ⊆ s → A t → ∃ i ∈ S, B i t)
    (bound : ∀ i ∈ S, prob s p (B i) ≤ v) : prob s p A ≤ S.card * v :=
  calc
    _ ≤ prob s p (fun t => ∃ i ∈ S, B i t) := prob_mono _ _ hp cover
    _ ≤ ∑ i ∈ S, prob s p (B i) := prob_union_le _ _ hp S B
    _ ≤ ∑ _i ∈ S, v := sum_le_sum bound
    _ = _ := by simp

lemma missing_bound {I : Type*} (d : Bool) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (A : Finset (Edge n) → Prop) (f g : I → Edge n) [Fintype I]
    (h : ∀ u, u ⊆ edges d n → A u →
      ∃ i, f i ∈ edges d n ∧ g i ∈ edges d n ∧ f i ≠ g i ∧ f i ∉ u ∧ g i ∉ u) :
    prob (edges d n) p A ≤ (Fintype.card I : ℝ)*(1-p)^2 := by
  rw [← card_univ]
  let B := fun (i : I) (u : Finset (Edge n)) =>
    f i ∈ edges d n ∧ g i ∈ edges d n ∧ f i ≠ g i ∧ f i ∉ u ∧ g i ∉ u
  apply cover_bound _ hp _ _ B
  · intro u hu ha
    obtain ⟨i,hi⟩ := h u hu ha
    exact ⟨i,mem_univ _,hi⟩
  intro i _
  by_cases e : f i ∈ edges d n ∧ g i ∈ edges d n ∧ f i ≠ g i
  · have sub : ({f i,g i} : Finset _) ⊆ edges d n := by exact insert_subset e.1 (singleton_subset_iff.mpr e.2.1)
    have le : prob (edges d n) p (B i) ≤
        prob (edges d n) p (fun u => Disjoint u {f i,g i}) := by
      apply prob_mono _ _ hp
      intro u _ b
      simp [disjoint_left]
      grind
    rw [prob_avoid _ _ sub] at le
    simpa [e.2.2] using le
  · have eq : B i = fun _ => False := by
      funext u; exact propext ⟨fun b => e ⟨b.1,b.2.1,b.2.2.1⟩,False.elim⟩
    rw [eq]
    simp [prob,avg,ind,sq_nonneg]

theorem dense_digraph_bound (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    1 - law true n p Core ≤ ((n:ℝ)*(1-p))^2 := by
  unfold law
  rw [← prob_not]
  have eq : ((n:ℝ)*(1-p))^2 = (Fintype.card (Edge n) : ℝ)*(1-p)^2 := by
    simp [Edge,pow_two,mul_mul_mul_comm]
  rw [eq]
  apply missing_bound true hp _ id Prod.swap
  intro u _ h
  have bad : ¬ Complete (Under (net true u)) := fun a =>
    h (core_of_tournament_cover net_loop a)
  unfold Complete Under at bad
  push Not at bad
  obtain ⟨a,b,ne,h₁,h₂⟩ := bad
  exact ⟨(a,b),key_mem true ne,key_mem true ne.symm,
    fun e => ne (congrArg Prod.fst e),fun e => h₁ ⟨ne,e⟩,fun e => h₂ ⟨ne.symm,e⟩⟩

lemma key_ne {a b c : Fin n} (h : c ≠ b) : key false a b ≠ key false a c := by
  simp [key,min_def,max_def]
  grind

theorem dense_graph_bound (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    law false n p Core - p^(n.choose 2) ∈ Set.Icc 0 ((n:ℝ)^3*(1-p)^2) := by
  rw [← edges_G,← full_mass]
  refine ⟨(prob_bounds _ _ hp _).1,?_⟩
  have eq : (n:ℝ)^3 = (Fintype.card (Fin n × Fin n × Fin n) : ℝ) := by
    simp; ring
  rw [eq]
  apply missing_bound false hp _ (fun i => key false i.1 i.2.1) (fun i => key false i.1 i.2.2)
  intro u hu h
  obtain ⟨core,nu⟩ := h
  have ex : ∃ i ∈ edges false n, i ∉ u := by
    by_contra! hn
    exact nu (Subset.antisymm hu hn)
  obtain ⟨⟨a,b⟩,hs,miss⟩ := ex
  have lt : a < b := by simpa [edges] using hs
  have e : Comp (net false u) a b := ⟨lt.ne,fun g => miss (by
    simpa [key,lt.le] using g.2)⟩
  have other : ∃ c, Comp (net false u) a c ∧ c ≠ b := by
    by_contra! no
    exact complement_leaf net_loop net_symm (x := b) (y := a) ⟨e,no⟩ core
  obtain ⟨c,hc,ne⟩ := other
  exact ⟨(a,b,c),key_mem false lt.ne,key_mem false hc.1,key_ne ne,
    fun k => e.2 ⟨e.1,k⟩,fun k => hc.2 ⟨hc.1,k⟩⟩

theorem dense_digraph_limit {p : ℕ → ℝ} (hp : Valid p) (h : Tendsto (t p) atTop (𝓝 0)) :
    Tendsto (fun n => law true n (p n) Core) atTop (𝓝 1) := by
  have a := (tendsto_const_nhds (x := (1:ℝ))).sub (h.pow 2)
  norm_num at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a tendsto_const_nhds
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).2)
  unfold t
  linarith [dense_digraph_bound n (hp.closed n)]

theorem dense_graph_approx {p : ℕ → ℝ} (hp : Valid p)
    (h : Tendsto (fun n : ℕ => (n:ℝ)^3*(1-p n)^2) atTop (𝓝 0)) :
    Approx (fun n => law false n (p n) Core) (fun n => p n^(n.choose 2)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => (dense_graph_bound n (hp.closed n)).1)
    (Eventually.of_forall fun n => (dense_graph_bound n (hp.closed n)).2)
end RT
