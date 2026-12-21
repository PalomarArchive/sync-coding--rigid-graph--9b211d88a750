module

public import RandomThresholds.LeafDivergence
public import RandomThresholds.DenseWindow
public import RandomThresholds.Digons

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

def MatchingKeys {n : ℕ} (u : Finset (Edge n)) := ∀ i, hits false u i ≤ 1

lemma prob_two_keys {E : Type*} [DecidableEq E] {s M : Finset E} {r : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hm : M ⊆ s) :
    prob s r (fun u => 2 ≤ (u ∩ M).card) ≤ (M.card:ℝ)^2*r^2 := by
  have e := cover_bound s hr (powersetCard 2 M) (fun u => 2 ≤ (u ∩ M).card)
    (fun U u => U ⊆ u) (r^2) (by
      intro u _ hu
      obtain ⟨U,hU,h⟩ := exists_subset_card_eq hu
      exact ⟨U,mem_powersetCard.mpr ⟨hU.trans inter_subset_right,h⟩,hU.trans inter_subset_left⟩)
    (by
      intro U hu
      obtain ⟨hU,h⟩ := mem_powersetCard.mp hu
      rw [prob_require _ _ (hU.trans hm),h])
  rw [card_powersetCard,Nat.cast_choose_two] at e
  apply e.trans
  gcongr
  nlinarith [Nat.cast_nonneg (α := ℝ) M.card]

theorem matching_bound (n : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    prob (edges false n) r (fun u => ¬ MatchingKeys u) ≤ (n:ℝ)^3*r^2 := by
  have e := cover_bound (edges false n) hr (univ : Finset (Fin n)) (fun u => ¬ MatchingKeys u)
    (fun i u => 2 ≤ hits false u i) ((n:ℝ)^2*r^2) (by
      intro u _ h
      unfold MatchingKeys at h
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact ⟨i,mem_univ _,hi⟩)
    (by
      intro i _
      apply (prob_two_keys hr (star_sub false i)).trans
      simp only [star_card,b,Bool.false_eq_true,ite_false,one_mul]
      gcongr
      omega)
  simpa only [card_univ,Fintype.card_fin,← mul_assoc,← pow_succ'] using e

lemma matching_leaf {n : ℕ} {u : Finset (Edge n)} (hu : u ⊆ edges false n)
    (hm : MatchingKeys u) : J false u = 0 ↔ u = ∅ := by
  constructor
  · intro h
    rw [J,card_eq_zero] at h
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨a,b⟩ e
    have hit : 0 < hits false u a :=
      card_pos.mpr ⟨(a,b),mem_inter.mpr ⟨e,mem_filter.mpr ⟨hu e,Or.inl rfl⟩⟩⟩
    have ha : a ∈ leaves false u := mem_leaves.mpr (le_antisymm (hm a) hit)
    simp [h] at ha
  · rintro rfl
    simp [J,leaves,hits]

theorem no_leaf_empty_bound (n : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    prob (edges false n) r (fun u => J false u = 0) - (1-r)^(n.choose 2) ∈
      Set.Icc 0 ((n:ℝ)^3*r^2) := by
  have e : prob (edges false n) r (fun u => u = ∅) = (1-r)^(n.choose 2) := by
    rw [prob_atom _ _ (empty_subset _)]
    simp [wt,edges_G]
  rw [← e]
  constructor
  · apply sub_nonneg.mpr
    apply prob_mono _ _ hr
    rintro _ _ rfl
    simp [J,leaves,hits]
  · apply sub_le_iff_le_add'.mpr
    apply le_trans _ (add_le_add (le_refl _) (matching_bound n hr))
    apply le_trans _ (prob_or_le _ hr _ _)
    exact prob_mono _ _ hr fun u hu hj => or_iff_not_imp_right.mpr fun h =>
      (matching_leaf hu (not_not.mp h)).mp hj

variable {p : ℕ → ℝ} {a : ℝ}

lemma Valid.flip (h : Valid p) : Valid (fun n => 1-p n) :=
  fun n => ⟨sub_pos.mpr (h n).2,sub_lt_self _ (h n).1⟩

lemma bounded_edge_scale (h : Tendsto (fun n : ℕ => (n:ℝ)^2*p n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (n:ℝ)^3*p n^2) atTop (𝓝 0) := by
  have e := scaled_vanish (p := fun n => 1-p n) (a := a) (by simpa using h)
  simpa using e.2.2

theorem matching_window (hp : Valid p) (h : Tendsto (fun n : ℕ => (n:ℝ)^2*p n) atTop (𝓝 a)) :
    Tendsto (fun n => prob (edges false n) (p n) MatchingKeys) atTop (𝓝 1) := by
  have e := (tendsto_const_nhds (x := (1:ℝ))).sub (bounded_edge_scale h)
  rw [sub_zero] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' e tendsto_const_nhds ?_
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).2)
  apply Eventually.of_forall
  intro n
  have g := matching_bound n (hp.closed n)
  rw [prob_not _ _ MatchingKeys] at g
  linarith

theorem no_leaf_matching (hp : Valid p)
    (h : Tendsto (fun n : ℕ => (n:ℝ)^2*p n) atTop (𝓝 a)) :
    Tendsto (fun n => prob (edges false n) (p n) (fun u => J false u = 0)) atTop
      (𝓝 (exp (-a/2))) := by
  have e := complete_limit hp.flip (a := a) (by simpa using h)
  have g := e.add (bounded_edge_scale h)
  rw [add_zero] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' e g
    (Eventually.of_forall fun n => sub_nonneg.mp (no_leaf_empty_bound n (hp.closed n)).1)
    (Eventually.of_forall fun n => sub_le_iff_le_add'.mp (no_leaf_empty_bound n (hp.closed n)).2)
end RT
