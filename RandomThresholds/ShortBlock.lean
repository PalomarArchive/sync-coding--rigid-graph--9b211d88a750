module

public import RandomThresholds.ShortThin

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}

variable {M : Finset (Edge n)} {k : ℕ}

lemma block_rare (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : Band n p) (hl : 1000 ≤ L n)
    (hk : 0 < k) (hm : M ⊆ edges false n) (hc : n*k ≤ 24*M.card) :
    prob (edges false n) p (fun u => (u ∩ M).card ≤ 3*k) ≤ exp (-(L n/100))^k := by
  apply le_trans _ (few_keys hp hm (3*k+1) |>.trans _)
  · exact prob_mono _ _ hp fun _ _ h => Nat.lt_succ_of_le h
  · rw [← exp_nat_mul,exp_le_exp]
    push_cast
    have a : (n:ℝ)*k ≤ 24*M.card := by exact_mod_cast hc
    have b : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith only [mul_le_mul_of_nonneg_right a hp.1,
      mul_le_mul_of_nonneg_right hs.1 (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) k),b]

def badBlock (D : Finset (Fin n) → Finset (Fin n) → Finset (Edge n))
    (W : Finset (Fin n)) (u : Finset (Edge n)) :=
  ¬ Tiny W ∧ ∃ T ∈ W.powerset, D W T ⊆ edges false n ∧
    n*W.card ≤ 24*(D W T).card ∧ (u ∩ D W T).card ≤ 3*W.card

def BlockFailure (D : Finset (Fin n) → Finset (Fin n) → Finset (Edge n))
    (u : Finset (Edge n)) := ∃ W : Finset (Fin n), W.Nonempty ∧ badBlock D W u

lemma not_tiny (h : LargeSize n) {W : Finset (Fin n)} (hw : ¬Tiny W) :
    2*L n ≤ W.card := by
  by_contra! bad
  apply hw
  apply (mul_le_mul_of_nonneg_right bad.le (pow_nonneg h.positive.le 16)).trans
  rw [mul_assoc,mul_comm (L n),← pow_succ]
  apply le_trans _ (scales h (j:=18) (by decide))
  rw [pow_succ _ 17,mul_comm 2]
  have := h.positive
  exact mul_le_mul_of_nonneg_left (by linarith [h.high]) (by positivity)

theorem block_tail (o : LargeSize n) (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : Band n p)
    (D : Finset (Fin n) → Finset (Fin n) → Finset (Edge n)) :
    prob (edges false n) p (BlockFailure D) ≤ 1/(n:ℝ) := by
  have hl : 1000 ≤ L n := by linarith [o.high]
  have r : 0 ≤ blockRate n := by unfold blockRate; positivity
  apply geo_profile hp _ (badBlock D) (fun _ _ h => h)
  intro W hw
  by_cases ht : Tiny W
  · have e (u) : ¬ badBlock D W u := fun h => h.1 ht
    simp [prob,avg,ind,e]
  apply le_trans _ (geo_large o (not_tiny o ht) r o.block_quarter)
  let A := fun T u => D W T ⊆ edges false n ∧
    n*W.card ≤ 24*(D W T).card ∧ (u ∩ D W T).card ≤ 3*W.card
  have b := cover_bound (edges false n) hp W.powerset (badBlock D W) A
    (exp (-(L n/100))^W.card) (fun _ _ h => h.2) (by
      intro T _
      by_cases e : D W T ⊆ edges false n ∧ n*W.card ≤ 24*(D W T).card
      · apply le_trans _ (block_rare hp hs hl hw e.1 e.2)
        exact prob_mono _ _ hp fun _ _ h => h.2.2
      · have g (u) : ¬ A T u := fun h => e ⟨h.1,h.2.1⟩
        simp [prob,avg,ind,g,pow_nonneg (exp_pos _).le])
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_pow] at b
  apply (mul_le_mul (choose_exp n W.card hw) b (prob_bounds _ _ hp _).1 (by positivity)).trans
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  unfold blockRate
  have e : exp 1 * n / (W.card:ℝ) ≤ exp 1 * L n^16 := by
    rw [div_le_iff₀ (by positivity)]
    unfold Tiny at ht
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge ht) (exp_pos 1).le]
  rw [mul_assoc (exp 1 * L n^16)]
  exact mul_le_mul_of_nonneg_right e (by positivity)

variable {u : Finset (Edge n)} {f : Fin n → Fin n}

lemma dense_test_count (h : Safe u) (hf : Pres (Comp (net false u)) f) (hi : Idempotent f)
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
    (g : ∀ x ∈ X, (nbrs (net false u) x ∩ Y).card ≤ 3) :
    (u ∩ M).card ≤ 3*X.card := by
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
    _ ≤ ∑ _x ∈ X, 3 := sum_le_sum fun i hi => card_image_le.trans (g i hi)
    _ = _ := by simp [mul_comm]

lemma dense_test_upper (h : Safe u) (hf : Pres (Comp (net false u)) f) :
    (u ∩ targetTests f).card ≤ 3*(targets f).card := by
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

theorem dense_block_witness (hn : 12 ≤ n) (h : Safe u)
    (hf : Proper (Comp (net false u)) f) (big : ¬ Tiny (active f)) :
    BlockFailure (denseBlock n) u := by
  have ne := card_pos.mp (Nat.pos_of_ne_zero (mt moved_zero.mp hf.2.2))
  refine ⟨active f,ne.mono subset_union_right,big,
    moved f,mem_powerset.mpr subset_union_right,?_⟩
  rw [denseBlock_eq]
  exact ⟨sdiff_subset.trans (inside_sub _),dense_test_count h hf.1 hf.2.1 hn,
    (dense_test_upper h hf.1).trans (Nat.mul_le_mul_left _ (card_le_card subset_union_left))⟩

lemma sparse_cross (h : Safe u) (hf : Pres (net false u) f) :
    (u ∩ crossing (moved f)).card ≤ 3*(moved f).card := by
  apply via_neighbors _ (fun _ he => sparse_fixed h hf he)
  intro e he
  obtain ⟨a,b⟩ := mem_sdiff.mp he
  rw [outside_moved] at b
  refine ⟨a,?_⟩
  rcases fixed_or_moved f e.1 with x|x <;> rcases fixed_or_moved f e.2 with y|y
  · exact (b (mem_union_right _ (mem_inside.mpr ⟨a,x,y⟩))).elim
  · exact Or.inr ⟨y,x⟩
  · exact Or.inl ⟨x,y⟩
  · exact (b (mem_union_left _ (mem_inside.mpr ⟨a,x,y⟩))).elim

theorem sparse_block_witness (h : Safe u) (hf : Proper (net false u) f)
    (big : ¬ Tiny (moved f)) (hs : n ≤ 24*(fixed f).card) :
    BlockFailure (sparseBlock n) u := by
  refine ⟨moved f,card_pos.mp (Nat.pos_of_ne_zero (mt moved_zero.mp hf.2.2)),
    big,∅,mem_powerset.mpr (empty_subset _),cross_sub _,?_,sparse_cross h hf.1⟩
  rw [sparseBlock,cross_card,outside_moved]
  linarith only [Nat.mul_le_mul_right (moved f).card hs]

def weakCut (p : ℝ) (W : Finset (Fin n)) (u : Finset (Edge n)) :=
  n ≤ 2*W.card ∧ 32 ≤ (univ \ W).card*p ∧ (u ∩ crossing W).card ≤ 3*W.card
def CutFailure (p : ℝ) (u : Finset (Edge n)) := ∃ W, weakCut p W u

lemma weakCut_bound (hp : p ∈ Set.Icc (0:ℝ) 1) (W : Finset (Fin n)) :
    prob (edges false n) p (weakCut p W) ≤ exp (-2*n) := by
  by_cases e : n ≤ 2*W.card ∧ 32 ≤ (univ \ W).card*p
  · apply le_trans _ ((few_keys hp (cross_sub W) (3*W.card+1)).trans _)
    · exact prob_mono _ _ hp fun _ _ h => Nat.lt_succ_of_le h.2.2
    rw [exp_le_exp,cross_card]
    push_cast
    have a : (n:ℝ) ≤ 2*W.card := by exact_mod_cast e.1
    have he : (1:ℝ) ≤ W.card := by
      by_contra! lt
      have c : W.card < 1 := by exact_mod_cast lt
      have g : (univ \ W).card ≤ n := by simpa using card_le_univ (univ \ W)
      have z : (univ \ W).card = 0 := by have := e.1; omega
      have b := e.2
      rw [z,Nat.cast_zero,zero_mul] at b
      norm_num at b
    linarith only [a,he,mul_le_mul_of_nonneg_left e.2 (Nat.cast_nonneg (α := ℝ) W.card)]
  · have a (u : Finset (Edge n)) : ¬weakCut p W u := fun h => e ⟨h.1,h.2.1⟩
    simp [prob,avg,ind,a,(exp_pos _).le]

theorem cut_failure_bound (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    prob (edges false n) p (CutFailure p) ≤ exp (-(n:ℝ)) := by
  have h := cover_bound (edges false n) hp (univ : Finset (Fin n)).powerset
    (CutFailure p) (weakCut p) (exp (-2*n))
    (fun _ _ ⟨W,e⟩ => ⟨W,mem_powerset.mpr (subset_univ _),e⟩)
    (fun W _ => weakCut_bound hp W)
  rw [card_powerset,card_univ,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h
  apply h.trans
  have a : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) a n) (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith

lemma sparse_image_small (h : Safe u) (hf : Proper (net false u) f) (big : ¬ Tiny (moved f))
    (a : ¬ BlockFailure (sparseBlock n) u) (c : ¬ CutFailure p u) : (fixed f).card*p < 32 := by
  have e : ¬ n ≤ 24*(fixed f).card := fun hs => a (sparse_block_witness h hf big hs)
  by_contra! b
  apply c
  refine ⟨moved f,by have := fixed_moved f; omega,?_,sparse_cross h hf.1⟩
  rwa [outside_moved]
end RT.Short
