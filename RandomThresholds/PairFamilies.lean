module

public import RandomThresholds.DigonMean

@[expose] public section
noncomputable section
namespace RT
open Finset Filter Real Topology
open scoped Classical
variable {n : ℕ} {p : ℝ} {S : Finset (Edge n)} {i : Edge n}

def ends (S : Finset (Edge n)) := S.image Prod.fst ∪ S.image Prod.snd
def holes (S : Finset (Edge n)) := S.biUnion fun i => arcs i.1 i.2
def allBad (S : Finset (Edge n)) (u : Finset (Edge n)) := ∀ i ∈ S, BadPair (net true u) i
def jointBad (p : ℝ) (S : Finset (Edge n)) := prob (edges true n) p (allBad S)

lemma end_le (S : Finset (Edge n)) : (ends S).card ≤ 2*S.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (add_le_add card_image_le card_image_le)

lemma mem_ends {e : Edge n} (h : e ∈ S) : e.1 ∈ ends S ∧ e.2 ∈ ends S :=
  ⟨mem_union_left _ (mem_image_of_mem _ h),mem_union_right _ (mem_image_of_mem _ h)⟩

lemma mem_touched {T : Finset (Fin n)} {e : Edge n} :
    e ∈ touched true T ↔ e ∈ edges true n ∧ (e.1 ∈ T ∨ e.2 ∈ T) := by
  simp only [touched,mem_biUnion,star,mem_filter]
  grind

lemma bad_reads (a c : Fin n) : Reads (star true c) (fun u => BadDigon (net true u) a c) := by
  intro u v eq
  by_cases h : a = c
  · subst a; simp [BadDigon]
  dsimp only
  rw [bad_digon_iff h,bad_digon_iff h]
  have sub : others a c ⊆ star true c := sdiff_subset
  have su := arcs_sub h
  rw [disjoint_left,disjoint_left]
  grind

lemma pair_reads (i : Edge n) (T : Finset (Fin n)) (h : i.1 ∈ T) (g : i.2 ∈ T) :
    Reads (touched true T) (fun u => BadPair (net true u) i) := by
  intro u v eq
  exact or_congr (bad_reads i.1 i.2 u v (fun _ he => eq _ (mem_biUnion.mpr ⟨_,g,he⟩)))
    (bad_reads i.2 i.1 u v (fun _ he => eq _ (mem_biUnion.mpr ⟨_,h,he⟩)))

lemma family_reads (S : Finset (Edge n)) : Reads (touched true (ends S)) (allBad S) := by
  intro u v eq
  exact forall_congr' fun i => forall_congr' fun hi =>
    pair_reads i _ (mem_ends hi).1 (mem_ends hi).2 u v eq

lemma holes_sub (h : S ⊆ edges false n) : holes S ⊆ edges true n := by
  intro e he
  obtain ⟨v,hv,hg⟩ := mem_biUnion.mp he
  exact star_sub true _ (arcs_sub (edge_ne (h hv)) hg)

lemma holes_card (h : S ⊆ edges false n) : (holes S).card = 2*S.card := by
  unfold holes
  rw [card_biUnion]
  · calc
      _ = ∑ _i ∈ S, 2 := sum_congr rfl fun _ hi => arcs_size (edge_ne (h hi))
      _ = _ := by simp [mul_comm]
  · rintro ⟨a,c⟩ hx ⟨v,w⟩ hy ne
    have x := h hx
    have y := h hy
    simp [edges] at x y
    apply disjoint_left.mpr
    simp [arcs]
    grind

lemma bad_hole {u : Finset (Edge n)} (h : BadPair (net true u) i) :
    Disjoint u (arcs i.1 i.2) := by
  rcases h with h|h
  · exact ((bad_digon_iff h.1 u).mp h).2
  · rw [arcs_swap]; exact ((bad_digon_iff h.1 u).mp h).2

lemma bad_all_holes {u : Finset (Edge n)} (h : allBad S u) : Disjoint u (holes S) :=
  (disjoint_biUnion_right _ _ _).mpr fun _ hi => bad_hole (h _ hi)

lemma joint_upper (hp : p ∈ Set.Icc (0:ℝ) 1) (h : S ⊆ edges false n) :
    jointBad p S ≤ (1-p)^(2*S.card) := by
  rw [← holes_card h,← prob_avoid _ _ (holes_sub h)]
  exact prob_mono _ _ hp (fun _ _ hu => bad_all_holes hu)

def bridge (i : Edge n) (S : Finset (Edge n)) :=
  touched true {i.1,i.2} ∩ touched true (ends S)

lemma bridge_size (ha : i.1 ∉ ends S) (hc : i.2 ∉ ends S) :
    (bridge i S).card ≤ 8*S.card := by
  let T : Finset (Fin n) := {i.1,i.2}
  have sub : bridge i S ⊆ (T ×ˢ ends S) ∪ (ends S ×ˢ T) := by
    rintro ⟨x,y⟩
    simp only [bridge,mem_inter,mem_touched,T,mem_product,mem_insert,mem_singleton,mem_union]
    grind
  have tt : T.card ≤ 2 := by
    by_cases h : i.1 = i.2 <;> simp [T,h]
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  rw [card_product,card_product]
  have e := Nat.mul_le_mul tt (end_le S)
  rw [mul_comm (ends S).card]
  omega

lemma bridge_disj (ha : i.1 ∉ ends S) (hc : i.2 ∉ ends S) :
    Disjoint (bridge i S) (arcs i.1 i.2) := by
  apply disjoint_left.mpr
  simp only [bridge,mem_inter,mem_touched,arcs,mem_insert,mem_singleton]
  grind

def filled (i : Edge n) (S : Finset (Edge n)) (u : Finset (Edge n)) :=
  BadPair (net true (u ∪ bridge i S)) i

lemma fill_reads (i : Edge n) (S : Finset (Edge n)) :
    Reads (touched true {i.1,i.2} \ touched true (ends S)) (filled i S) := by
  intro u v eq
  apply pair_reads i {i.1,i.2} (by simp) (by simp)
  intro e he
  by_cases h : e ∈ touched true (ends S)
  · simp [bridge,he,h]
  · simp [bridge,h,eq e (mem_sdiff.mpr ⟨he,h⟩)]

lemma fill_more {u : Finset (Edge n)} (h : BadPair (net true u) i)
    (ha : i.1 ∉ ends S) (hc : i.2 ∉ ends S) : filled i S u := by
  have d := disjoint_union_left.mpr ⟨bad_hole h,bridge_disj ha hc⟩
  rcases h with h|h
  · exact Or.inl ((bad_digon_iff h.1 _).mpr
      ⟨((bad_digon_iff h.1 _).mp h).1.trans subset_union_left,d⟩)
  · exact Or.inr ((bad_digon_iff h.1 _).mpr
      ⟨((bad_digon_iff h.1 _).mp h).1.trans subset_union_left,by rw [arcs_swap]; exact d⟩)

lemma fill_independent (p : ℝ) (i : Edge n) (S : Finset (Edge n)) :
    prob (edges true n) p (fun u => allBad S u ∧ filled i S u) =
    jointBad p S * prob (edges true n) p (filled i S) := by
  apply prob_indep _ (touched_sub _ _) (sdiff_subset.trans (touched_sub _ _)) _
    (family_reads S) (fill_reads i S)
  exact disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 h
end RT
