module

public import RandomThresholds.SparseSmall

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {u : Finset (Edge n)} {f : Fin n → Fin n} {p : ℝ}

def crossing (W : Finset (Fin n)) := edges false n \ (inside W ∪ inside (univ \ W))

lemma cross_sub (W : Finset (Fin n)) : crossing W ⊆ edges false n := sdiff_subset

lemma cross_card (W : Finset (Fin n)) :
    (crossing W).card = W.card*(univ \ W).card := by
  have d : Disjoint (inside W) (inside (univ \ W)) := by
    apply disjoint_left.mpr
    intro e he a
    exact (mem_sdiff.mp (mem_inside.mp a).2.1).2 (mem_inside.mp he).2.1
  have sub := union_subset (inside_sub W) (inside_sub (univ \ W))
  have h : W.card ≤ n := by simpa using card_le_univ W
  apply Nat.cast_injective (R := ℝ)
  rw [crossing,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),card_union_of_disjoint d,
    Nat.cast_add,inside_size,inside_size,edges_G,Nat.cast_choose_two,Nat.cast_mul,
    card_sdiff_of_subset (subset_univ W),card_univ,Fintype.card_fin,Nat.cast_sub h]
  ring

lemma sparse_cross (h : LocallySparse u) (hf : Pres (net false u) f) :
    (u ∩ crossing (moved f)).card ≤ 2*(moved f).card := by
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

def sparseBlock (n : ℕ) (W _ : Finset (Fin n)) := crossing W

theorem sparse_block_witness (h : GoodLocal u) (hf : Proper (net false u) f)
    (g : twoPlus false u) (hs : n ≤ 24*(fixed f).card) :
    BlockFailure (sparseBlock n) u := by
  refine ⟨moved f,card_pos.mp (Nat.pos_of_ne_zero (mt moved_zero.mp hf.2.2)),
    sparse_not_tiny h hf g,∅,mem_powerset.mpr (empty_subset _),cross_sub _,?_,sparse_cross h.1 hf.1⟩
  rw [sparseBlock,cross_card,outside_moved]
  linarith only [Nat.mul_le_mul_right (moved f).card hs]

def weakCut (p : ℝ) (W : Finset (Fin n)) (u : Finset (Edge n)) :=
  n ≤ 2*W.card ∧ 32 ≤ (univ \ W).card*p ∧ (u ∩ crossing W).card ≤ 2*W.card
def CutFailure (p : ℝ) (u : Finset (Edge n)) := ∃ W, weakCut p W u

lemma weakCut_bound (hp : p ∈ Set.Icc (0:ℝ) 1) (W : Finset (Fin n)) :
    prob (edges false n) p (weakCut p W) ≤ exp (-2*n) := by
  by_cases e : n ≤ 2*W.card ∧ 32 ≤ (univ \ W).card*p
  · apply le_trans _ ((few_keys hp (cross_sub W) (2*W.card+1)).trans _)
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

lemma sparse_image_small (h : GoodLocal u) (hf : Proper (net false u) f) (g : twoPlus false u)
    (a : ¬ BlockFailure (sparseBlock n) u) (c : ¬ CutFailure p u) : (fixed f).card*p < 32 := by
  have e : ¬ n ≤ 24*(fixed f).card := fun hs => a (sparse_block_witness h hf g hs)
  by_contra! b
  apply c
  refine ⟨moved f,by have := fixed_moved f; omega,?_,sparse_cross h.1 hf.1⟩
  rwa [outside_moved]
end RT
