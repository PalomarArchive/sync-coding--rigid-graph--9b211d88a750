module

public import RandomThresholds.PairFamilies

@[expose] public section
noncomputable section
namespace RT
open Finset Filter Real Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {S : Finset (Edge n)} {i : Edge n}

lemma relaxation_cost {E : Type*} [DecidableEq E] {s M C : Finset E}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hm : M ⊆ s) (hc : C ⊆ s) (d : Disjoint C M)
    (A B : Finset E → Prop) (h : ∀ u, B u → Disjoint u M)
    (eq : ∀ u, C ⊆ u → B u → A u) :
    prob s p B ≤ prob s p A + C.card*(1-p)^(M.card+1) := by
  let D := fun (e : E) (u : Finset E) => Disjoint u (insert e M)
  have sub : prob s p B ≤ prob s p (fun u => A u ∨ ∃ e ∈ C, D e u) := by
    apply prob_mono _ _ hp
    intro u _ hu
    by_cases le : C ⊆ u
    · exact Or.inl (eq _ le hu)
    · have g : ∃ e ∈ C, e ∉ u := by
        by_contra! bad
        exact le bad
      obtain ⟨e,he,hne⟩ := g
      exact Or.inr ⟨e,he,disjoint_insert_right.mpr ⟨hne,h u hu⟩⟩
  apply sub.trans
  apply (prob_or_le _ hp _ _).trans
  apply add_le_add (le_refl _)
  apply cover_bound _ hp C _ D _ (fun _ _ a => a)
  intro e he
  unfold D
  rw [prob_avoid _ _ (insert_subset (hc he) hm),card_insert_of_notMem (disjoint_left.mp d he)]

lemma bridge_holes (i : Edge n) (S : Finset (Edge n))
    (ha : i.1 ∉ ends S) (hc : i.2 ∉ ends S) : Disjoint (bridge i S) (holes (insert i S)) := by
  unfold holes
  rw [biUnion_insert,disjoint_union_right]
  refine ⟨bridge_disj ha hc,?_⟩
  rw [disjoint_biUnion_right]
  intro e he
  obtain ⟨he1,he2⟩ := mem_ends he
  apply disjoint_left.mpr
  simp only [bridge,mem_inter,mem_touched,arcs,mem_insert,mem_singleton]
  grind

lemma allBad_insert (i : Edge n) (S : Finset (Edge n)) (u : Finset (Edge n)) :
    allBad (insert i S) u ↔ allBad S u ∧ BadPair (net true u) i := by
  simp [allBad,and_comm]

lemma pair_family_prob (p : ℝ) (S : Finset (Edge n)) (i : Edge n) :
    jointBad p (insert i S) = prob (edges true n) p (fun u => allBad S u ∧ BadPair (net true u) i) :=
  prob_congr _ _ (fun u _ => allBad_insert i S u)

theorem joint_pair_error (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : S ⊆ edges false n)
    (hi : i ∈ edges false n) (ha : i.1 ∉ ends S) (hc : i.2 ∉ ends S) :
    |jointBad p (insert i S) - jointBad p S * pairProb n p| ≤
      (8:ℝ)*S.card*(1-p)^(2*S.card+3) := by
  have ne := edge_ne hi
  have hq := sub_nonneg.mpr hp.2
  have hn : i ∉ S := fun h => ha (mem_ends h).1
  have e : prob (edges true n) p (fun u => BadPair (net true u) i) = pairProb n p :=
    pair_probability hi p
  have sub : bridge i S ⊆ edges true n := inter_subset_left.trans (touched_sub _ _)
  have up : pairProb n p ≤ prob (edges true n) p (filled i S) := by
    rw [← e]
    exact prob_mono _ _ hp (fun _ _ h => fill_more h ha hc)
  have above : jointBad p (insert i S) ≤ jointBad p S * prob (edges true n) p (filled i S) := by
    rw [← fill_independent,pair_family_prob]
    exact prob_mono _ _ hp (fun _ _ h => ⟨h.1,fill_more h.2 ha hc⟩)
  have low := relaxation_cost hp ((arcs_sub ne).trans (star_sub true _)) sub (bridge_disj ha hc)
    (fun u => BadPair (net true u) i) (filled i S)
    (fun u h => disjoint_union_left.mp (bad_hole h) |>.1)
    (fun u g h => by simpa [filled,union_eq_left.mpr g] using h)
  rw [arcs_size ne,e] at low
  have sub' := insert_subset hi hs
  have both := relaxation_cost hp (holes_sub sub') sub (bridge_holes i S ha hc)
    (allBad (insert i S)) (fun u => allBad S u ∧ filled i S u)
    (fun u h => by
      unfold holes
      rw [biUnion_insert,disjoint_union_right]
      exact ⟨(disjoint_union_left.mp (bad_hole h.2)).1,bad_all_holes h.1⟩)
    (fun u g h => (allBad_insert i S u).mpr
      ⟨h.1,by simpa [filled,union_eq_left.mpr g] using h.2⟩)
  rw [fill_independent,holes_card sub',card_insert_of_notMem hn,
    show 2*(S.card+1)+1 = 2*S.card+3 by omega] at both
  have nn : 0 ≤ jointBad p S := (prob_bounds _ _ hp _).1
  have cnt : ((bridge i S).card:ℝ) ≤ 8*S.card := by exact_mod_cast bridge_size ha hc
  have g := mul_le_mul_of_nonneg_right cnt (pow_nonneg hq (2*S.card+3))
  have up' := joint_upper hp hs
  change jointBad p S * _ ≤ jointBad p (insert i S) + _ at both
  rw [abs_le]
  constructor
  · linarith only [both,g,mul_le_mul_of_nonneg_left up nn]
  · have h := mul_le_mul_of_nonneg_right up'
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (bridge i S).card) (pow_nonneg hq 3))
    rw [pow_add] at g ⊢
    norm_num at low
    linarith only [h,g,above,mul_le_mul_of_nonneg_left low nn]
end RT
