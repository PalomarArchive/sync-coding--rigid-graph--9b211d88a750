module

public import RandomThresholds.PairError

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

lemma add_one_subset_sum {E : Type*} [DecidableEq E] (s : Finset E) (k : ℕ)
    (f : Finset E → ℝ) :
    ∑ S ∈ powersetCard k s, ∑ i ∈ s, (if i ∈ S then 0 else f (insert i S)) =
      ((k:ℝ)+1) * ∑ T ∈ powersetCard (k+1) s, f T := by
  have e (T : Finset E) (h : T ∈ powersetCard (k+1) s) :
      ((k:ℝ)+1)*f T = ∑ i ∈ s, (if i ∈ T then f T else 0) := by
    have eq : s.filter (· ∈ T) = T := by
      ext i; simp; exact fun h' => (mem_powersetCard.mp h).1 h'
    rw [← sum_filter,eq,sum_const,(mem_powersetCard.mp h).2]
    simp
  rw [mul_sum,sum_congr (s₁ := powersetCard (k+1) s) rfl e,sum_comm,
    sum_comm (s := powersetCard (k+1) s)]
  apply sum_congr rfl
  intro i hi
  simp only [show ∀ S : Finset E, (if i ∈ S then (0:ℝ) else f (insert i S)) =
      if i ∉ S then f (insert i S) else 0 from fun S => by by_cases g : i ∈ S <;> simp [g]]
  rw [← sum_filter,← sum_filter]
  refine sum_bij' (fun S _ => insert i S) (fun T _ => T.erase i) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨h,g⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi (mem_powersetCard.mp h).1,
      by rw [card_insert_of_notMem g,(mem_powersetCard.mp h).2]⟩,mem_insert_self _ _⟩
  · intro T hT
    obtain ⟨h,g⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans (mem_powersetCard.mp h).1,
      by rw [card_erase_of_mem g,(mem_powersetCard.mp h).2]; omega⟩,notMem_erase _ _⟩
  · intro S hS; exact erase_insert (mem_filter.mp hS).2
  · intro T hT; exact insert_erase (mem_filter.mp hT).2
  · intro S hS; rfl

variable {n : ℕ} {p : ℝ} {S : Finset (Edge n)} {i : Edge n}

def BM (n : ℕ) (p : ℝ) (k : ℕ) := binMoment (edges true n) p (fun u => Z (net true u)) k

lemma BM_sum (n : ℕ) (p : ℝ) (k : ℕ) :
    BM n p k = ∑ S ∈ powersetCard k (edges false n), jointBad p S := by
  unfold BM Z
  rw [moment_subsets]
  have eq : powersetCard k (edges false n) =
      (powersetCard k (univ : Finset (Edge n))).filter (· ⊆ edges false n) := by
    ext S; simp [mem_powersetCard,and_comm]
  rw [eq,sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases h : S ⊆ edges false n
  · rw [ite_eq_left h]
    apply prob_congr
    intro u _
    exact ⟨fun g i hi => (mem_filter.mp (g hi)).2,
      fun g i hi => mem_filter.mpr ⟨h hi,g i hi⟩⟩
  · rw [ite_eq_right h]
    have he (u : Finset (Edge n)) : ¬ S ⊆ Zset (net true u) :=
      fun g => h (g.trans (filter_subset _ _))
    simp [prob,avg,ind,he]

lemma pair_bounds (hp : p ∈ Set.Icc (0:ℝ) 1) (hi : i ∈ edges false n) :
    0 ≤ pairProb n p ∧ pairProb n p ≤ (1-p)^2 := by
  rw [← pair_probability hi p]
  refine ⟨(prob_bounds _ _ hp _).1,?_⟩
  have h := edge_ne hi
  rw [← arcs_size h,← prob_avoid _ _ ((arcs_sub h).trans (star_sub true _))]
  exact prob_mono _ _ hp (fun _ _ hu => bad_hole hu)

def closeKeys (S : Finset (Edge n)) := (edges false n).filter fun i =>
  i.1 ∈ ends S ∨ i.2 ∈ ends S

lemma close_card (S : Finset (Edge n)) : (closeKeys S).card ≤ 4*S.card*n := by
  have h : closeKeys S ⊆ ((ends S) ×ˢ univ) ∪ (univ ×ˢ (ends S)) := by
    intro i hi
    simpa using (mem_filter.mp hi).2
  apply (card_le_card h).trans
  apply (card_union_le _ _).trans
  rw [card_product,card_product,card_univ,Fintype.card_fin,mul_comm n]
  linarith only [Nat.mul_le_mul_right n (end_le S)]

lemma increment_error (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : S ⊆ edges false n)
    (hi : i ∈ edges false n) :
    |(if i ∈ S then 0 else jointBad p (insert i S)) - jointBad p S * pairProb n p| ≤
      (if i ∈ closeKeys S then (1-p)^(2*S.card+2) else 0) +
      8*(S.card:ℝ)*(1-p)^(2*S.card+3) := by
  have nn := sub_nonneg.mpr hp.2
  split_ifs with his hcl hcl
  · rw [zero_sub,abs_neg,abs_of_nonneg (mul_nonneg (show 0 ≤ jointBad p S from (prob_bounds _ _ hp _).1) (pair_bounds hp hi).1)]
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [pow_add]
    exact mul_le_mul (joint_upper hp hs) (pair_bounds hp hi).2 (pair_bounds hp hi).1 (by positivity)
  · exact (hcl (mem_filter.mpr ⟨hi,Or.inl (mem_ends his).1⟩)).elim
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have g := joint_upper hp (insert_subset hi hs)
    rw [card_insert_of_notMem his,show 2*(S.card+1) = 2*S.card+2 by omega] at g
    have a : jointBad p S * pairProb n p ≤ (1-p)^(2*S.card+2) := by
      rw [pow_add]
      exact mul_le_mul (joint_upper hp hs) (pair_bounds hp hi).2 (pair_bounds hp hi).1 (by positivity)
    have b : 0 ≤ jointBad p (insert i S) := (prob_bounds _ _ hp _).1
    have c : 0 ≤ jointBad p S * pairProb n p :=
      mul_nonneg (prob_bounds _ _ hp _).1 (pair_bounds hp hi).1
    rw [abs_le]
    constructor <;> linarith
  · rw [zero_add]
    have e : ¬(i.1 ∈ ends S ∨ i.2 ∈ ends S) := fun h => hcl (mem_filter.mpr ⟨hi,h⟩)
    exact joint_pair_error hp hs hi (not_or.mp e).1 (not_or.mp e).2

lemma edge_sq (n : ℕ) : ((edges false n).card:ℝ) ≤ (n:ℝ)^2 := by
  rw [edges_G]
  exact_mod_cast Nat.choose_le_pow n 2

lemma row_error (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : S ⊆ edges false n) :
    |(∑ i ∈ edges false n, if i ∈ S then 0 else jointBad p (insert i S)) -
        jointBad p S * ((n.choose 2:ℝ)*pairProb n p)| ≤
      4*S.card*(n:ℝ)*(1-p)^(2*S.card+2) + (n:ℝ)^2*(8*S.card*(1-p)^(2*S.card+3)) := by
  have hl : (edges false n).filter (· ∈ closeKeys S) = closeKeys S := by
    ext i; simp [closeKeys]
  have eq : jointBad p S * ((n.choose 2:ℝ)*pairProb n p) =
      ∑ _i ∈ edges false n, jointBad p S * pairProb n p := by simp [edges_G]; ring
  rw [eq,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun _ hi => increment_error hp hs hi)).trans
  rw [sum_add_distrib,← sum_filter,hl,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have nn := sub_nonneg.mpr hp.2
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast close_card S) (by positivity))
    (mul_le_mul_of_nonneg_right (edge_sq n) (by positivity))
end RT
