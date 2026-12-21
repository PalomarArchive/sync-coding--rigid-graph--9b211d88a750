module

public import RandomThresholds.CentralRight

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n B : ℕ}

def nonNbr (R : Network (Fin n)) (U : Finset (Fin n)) (x : Fin n) :=
  U.filter (fun y => ¬R x y)

lemma clique_cover (R : Network (Fin n)) (loop : Loopless R) (sym : ∀ x y, R x y → R y x)
    (W : Finset (Fin n)) :
    ∃ C ⊆ W, CliqueOn R C ∧ W ⊆ C.biUnion (nonNbr R W) := by
  let F := W.powerset.filter (CliqueOn R)
  have emp : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [CliqueOn]⟩
  obtain ⟨C,hc,mx⟩ := exists_max_image F card ⟨∅,emp⟩
  obtain ⟨a,b⟩ := mem_filter.mp hc
  have c := mem_powerset.mp a
  refine ⟨C,c,b,?_⟩
  intro x hx
  by_contra h
  have e (y) (hy : y ∈ C) : R y x := by
    by_contra he
    exact h (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,he⟩⟩)
  have ne : x ∉ C := fun h => loop x (e x h)
  have g : insert x C ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hx,c⟩),?_⟩
    intro i hi j hj ij
    rcases mem_insert.mp hi with ei|hci <;> rcases mem_insert.mp hj with ej|hcj
    · exact (ij (ei.trans ej.symm)).elim
    · rw [ei]; exact sym _ _ (e _ hcj)
    · rw [ej]; exact e _ hci
    · exact b i hci j hcj ij
  have ct := mx _ g
  rw [card_insert_of_notMem ne] at ct
  omega

lemma deficit_bound (R : Network (Fin n)) (loop : Loopless R) (sym : ∀ x y, R x y → R y x)
    (hb : 1 ≤ B) (h : CliqueLimit R B) (U : Finset (Fin n)) :
    U.card^2 ≤ 4*B*∑ x ∈ U, (nonNbr R U x).card := by
  let W := U.filter (fun x => 2*B*(nonNbr R U x).card < U.card)
  have sub : W ⊆ U := filter_subset _ _
  obtain ⟨C,hc,cl,cov⟩ := clique_cover R loop sym W
  have cw : 2*W.card ≤ U.card := by
    apply Nat.le_of_mul_le_mul_left _ hb
    calc
      B * (2 * W.card) = 2*B*W.card := by ring
      _ ≤ 2*B*∑ x ∈ C, (nonNbr R W x).card :=
        Nat.mul_le_mul_left _ ((card_le_card cov).trans card_biUnion_le)
      _ ≤ ∑ _x ∈ C, U.card := by
        rw [mul_sum]
        apply sum_le_sum
        intro x hx
        exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sub))).trans
          (mem_filter.mp (hc hx)).2.le
      _ ≤ _ := by simpa using Nat.mul_le_mul_right U.card (h C cl)
  have le : U.card ≤ 2*(U \ W).card := by rw [card_sdiff_of_subset sub]; omega
  have g : (U \ W).card * U.card ≤ 2*B*∑ x ∈ U, (nonNbr R U x).card := by
    calc
      _ = ∑ _x ∈ U \ W, U.card := by simp
      _ ≤ ∑ x ∈ U \ W, 2*B*(nonNbr R U x).card := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hu,hw⟩ := mem_sdiff.mp hx
        exact le_of_not_gt fun e => hw (mem_filter.mpr ⟨hu,e⟩)
      _ ≤ _ := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset sdiff_subset)
  linarith only [g,Nat.mul_le_mul_right U.card le]

lemma pull_clique {R : Network (Fin n)} (h : CliqueLimit R B) (loop : Loopless R)
    (f : Fin n → Fin n) : CliqueLimit (fun a b => R (f a) (f b)) B := by
  intro C hc
  have inj : Set.InjOn f (C : Set (Fin n)) := by
    intro i hi j hj e
    by_contra ne
    have a : R (f i) (f j) := hc i hi j hj ne
    exact loop _ (e ▸ a)
  rw [← card_image_of_injOn inj]
  apply h
  intro i hi j hj ij
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  exact hc _ hx _ hy (fun eq => ij (congrArg f eq))
end RT
