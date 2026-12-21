module

public import RandomThresholds.LargeBlocks

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {u : Finset (Edge n)} {f : Fin n → Fin n}

def denseBlock (n : ℕ) (W T : Finset (Fin n)) :=
  inside (univ \ T) \ inside (univ \ W)

lemma outside_moved (f : Fin n → Fin n) : univ \ moved f = fixed f := by
  ext; simp [mem_moved,mem_fixed]

lemma outside_active (f : Fin n → Fin n) : univ \ active f = fixed f \ targets f := by
  ext; simp [active,mem_moved,mem_fixed,and_comm]

lemma denseBlock_eq (f : Fin n → Fin n) :
    denseBlock n (active f) (moved f) = targetTests f := by
  rw [denseBlock,outside_active,outside_moved,targetTests]

lemma dense_test_count (h : LocallySparse u) (hf : Pres (Comp (net false u)) f) (hi : Idempotent f)
    (hn : 12 ≤ n) : n*(active f).card ≤ 24*(targetTests f).card := by
  have s : (n:ℝ) ≤ (fixed f).card*(3:ℝ) := by
    exact_mod_cast fixed_lower (dense_fiber_limit h hf) hi
  have a : ((targets f).card:ℝ) ≤ (fixed f).card := by exact_mod_cast card_le_card (targets_fixed hi)
  have b : ((active f).card:ℝ) ≤ 3*(targets f).card := by exact_mod_cast dense_active_size h hf hi
  have c : (12:ℝ) ≤ n := by exact_mod_cast hn
  have g : (n:ℝ) ≤ 8*((fixed f).card-((targets f).card+1:ℝ)/2) := by linarith
  have e : (n:ℝ)*(active f).card ≤ 24*(targetTests f).card := by
    rw [targetTests_size hi]
    linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) (targets f).card)]
  exact_mod_cast e

lemma via_neighbors {X Y : Finset (Fin n)} {M : Finset (Edge n)}
    (h : ∀ e ∈ M, e ∈ edges false n ∧ (e.1 ∈ X ∧ e.2 ∈ Y ∨ e.2 ∈ X ∧ e.1 ∈ Y))
    (g : ∀ x ∈ X, (nbrs (net false u) x ∩ Y).card ≤ 2) :
    (u ∩ M).card ≤ 2*X.card := by
  let W := fun x => (nbrs (net false u) x ∩ Y).image (key false x)
  have sub : u ∩ M ⊆ X.biUnion W := by
    intro e he
    obtain ⟨hu,hm⟩ := mem_inter.mp he
    obtain ⟨a,b⟩ := h e hm
    have ed : net false u e.1 e.2 := ⟨edge_ne a,by rwa [edge_key a]⟩
    rcases b with ⟨x,y⟩|⟨x,y⟩
    · exact mem_biUnion.mpr ⟨e.1,x,mem_image.mpr ⟨e.2,mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,ed⟩,y⟩,edge_key a⟩⟩
    · exact mem_biUnion.mpr ⟨e.2,x,mem_image.mpr ⟨e.1,mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,net_symm _ _ ed⟩,y⟩,(key_swap _ _).trans (edge_key a)⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  calc
    _ ≤ ∑ _x ∈ X, 2 := sum_le_sum fun i hi => card_image_le.trans (g i hi)
    _ = _ := by simp [mul_comm]

lemma dense_test_upper (h : LocallySparse u) (hf : Pres (Comp (net false u)) f) :
    (u ∩ targetTests f).card ≤ 2*(targets f).card := by
  apply via_neighbors _ (fun _ he => dense_few_fixed h hf he)
  intro e he
  obtain ⟨a,b⟩ := mem_sdiff.mp he
  obtain ⟨m,l,r⟩ := mem_inside.mp a
  refine ⟨m,?_⟩
  by_cases x : e.1 ∈ targets f
  · exact Or.inl ⟨x,r⟩
  · apply Or.inr
    refine ⟨?_,l⟩
    by_contra y
    exact b (mem_inside.mpr ⟨m,mem_sdiff.mpr ⟨l,x⟩,mem_sdiff.mpr ⟨r,y⟩⟩)

theorem dense_block_witness (hn : 12 ≤ n) (h : GoodLocal u)
    (hf : Proper (Comp (net false u)) f) (hj : J false u = 0) :
    BlockFailure (denseBlock n) u := by
  have ne := card_pos.mp (Nat.pos_of_ne_zero (mt moved_zero.mp hf.2.2))
  refine ⟨active f,ne.mono subset_union_right,dense_not_tiny h hf hj,
    moved f,mem_powerset.mpr subset_union_right,?_⟩
  rw [denseBlock_eq]
  exact ⟨sdiff_subset.trans (inside_sub _),dense_test_count h.1 hf.1 hf.2.1 hn,
    (dense_test_upper h.1 hf.1).trans (Nat.mul_le_mul_left _ (card_le_card subset_union_left))⟩

theorem dense_noncore (hn : 12 ≤ n) (h : GoodLocal u)
    (hj : J false u = 0) (hc : ¬ Core (Comp (net false u))) :
    BlockFailure (denseBlock n) u := by
  obtain ⟨f,hf⟩ := not_not.mp (mt core_iff_no_retraction.mpr hc)
  exact dense_block_witness hn h hf hj
end RT
