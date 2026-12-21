module

public import RandomThresholds.Law
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
noncomputable section
namespace RT
open Finset Real
open scoped Classical

variable {E : Type*} [DecidableEq E]

/-- Boolean membership is constant along every arrow of f. -/
def Stable (f : E → E) (s : Finset E) := ∀ i, f i ∈ s ↔ i ∈ s

def configs (f : E → E) (s : Finset E) := s.powerset.filter (Stable f)

omit [DecidableEq E] in
lemma mem_configs {f : E → E} {s t : Finset E} :
    t ∈ configs f s ↔ t ⊆ s ∧ Stable f t := by simp [configs]

lemma stable_block {f : E → E} {s : Finset E} (hs : Stable f s) (ne : s.Nonempty) :
    ∃ C : Finset E, C ⊆ s ∧ C.Nonempty ∧ Stable f C ∧
      ∀ t ∈ configs f s, Disjoint t C ∨ C ⊆ t := by
  obtain ⟨a,ha⟩ := ne
  let C := s.filter fun i => ∀ t ∈ configs f s, i ∈ t ↔ a ∈ t
  refine ⟨C,filter_subset _ _,⟨a,mem_filter.mpr ⟨ha,by simp⟩⟩,?_,?_⟩
  · intro i
    simp only [C,mem_filter,hs i]
    exact and_congr_right fun _ => forall_congr' fun t => forall_congr' fun ht =>
      iff_congr ((mem_configs.mp ht).2 i) Iff.rfl
  · intro t ht
    by_cases h : a ∈ t
    · exact Or.inr (fun _ hi => ((mem_filter.mp hi).2 t ht).mpr h)
    · exact Or.inl (disjoint_left.mpr fun _ m hi => h (((mem_filter.mp hi).2 t ht).mp m))

def invWeight (f : E → E) (s : Finset E) (q : ℝ) (a : E → ℝ) :=
  ∑ t ∈ configs f s, q^(s.card-t.card) * ∏ i ∈ t, a i

lemma split_configs {f : E → E} {s C : Finset E}
    (sub : C ⊆ s) (hc : Stable f C)
    (block : ∀ t ∈ configs f s, Disjoint t C ∨ C ⊆ t) :
    configs f s = configs f (s \ C) ∪ (configs f (s \ C)).image (· ∪ C) := by
  ext t
  rw [mem_union,mem_image]
  constructor
  · intro ht
    obtain ⟨hts,st⟩ := mem_configs.mp ht
    rcases block t ht with dis|le
    · left
      exact mem_configs.mpr ⟨fun i hi => mem_sdiff.mpr ⟨hts hi,disjoint_left.mp dis hi⟩,st⟩
    · right
      refine ⟨t \ C,mem_configs.mpr ⟨sdiff_subset_sdiff hts (Subset.refl _),?_⟩,
        sdiff_union_of_subset le⟩
      intro i
      simp only [mem_sdiff,st i,hc i]
  · rintro (ht | ⟨u,hu,rfl⟩)
    · exact mem_configs.mpr ⟨(mem_configs.mp ht).1.trans sdiff_subset,(mem_configs.mp ht).2⟩
    · obtain ⟨le,st⟩ := mem_configs.mp hu
      refine mem_configs.mpr ⟨union_subset (le.trans sdiff_subset) sub,?_⟩
      intro i
      simp only [mem_union,st i,hc i]

lemma invWeight_split {f : E → E} {s C : Finset E}
    (sub : C ⊆ s) (ne : C.Nonempty) (hc : Stable f C)
    (block : ∀ t ∈ configs f s, Disjoint t C ∨ C ⊆ t) (q : ℝ) (a : E → ℝ) :
    invWeight f s q a = invWeight f (s \ C) q a * (q^C.card + ∏ i ∈ C, a i) := by
  have dis (t) (ht : t ∈ configs f (s \ C)) : Disjoint t C :=
    disjoint_left.mpr fun _ hi => (mem_sdiff.mp ((mem_configs.mp ht).1 hi)).2
  have disj : Disjoint (configs f (s \ C)) ((configs f (s \ C)).image (· ∪ C)) := by
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨u,_,rfl⟩ := mem_image.mp hu
    obtain ⟨i,hi⟩ := ne
    exact disjoint_left.mp (dis _ ht) (mem_union_right _ hi) hi
  have inj : Set.InjOn (fun t => t ∪ C) ↑(configs f (s \ C)) := by
    intro t ht u hu h
    have x := disjoint_left.mp (dis _ ht)
    have y := disjoint_left.mp (dis _ hu)
    change t ∪ C = u ∪ C at h
    ext i
    have := Finset.ext_iff.mp h i
    simp only [mem_union] at this
    grind
  unfold invWeight
  rw [split_configs sub hc block,sum_union disj,sum_image inj,mul_add,sum_mul,sum_mul]
  have size := card_le_card sub
  congr 1
  · apply sum_congr rfl
    intro t ht
    have le := card_le_card (mem_configs.mp ht).1
    rw [card_sdiff_of_subset sub] at le ⊢
    rw [show s.card-t.card = s.card-C.card-t.card+C.card by omega,pow_add]
    ring
  · apply sum_congr rfl
    intro t ht
    rw [card_union_of_disjoint (dis _ ht),prod_union (dis _ ht),card_sdiff_of_subset sub]
    rw [show s.card-(t.card+C.card) = s.card-C.card-t.card by omega]
    ring

lemma two_power_bound {q a : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) {m : ℕ} (hm : 2 ≤ m) :
    q^m + a^m ≤ (√(q^2+a^2))^m := by
  have h : 0 ≤ q^2+a^2 := by positivity
  have h1 := (Real.le_sqrt hq h).mpr (le_add_of_nonneg_right (sq_nonneg a))
  have h2 := (Real.le_sqrt ha h).mpr (le_add_of_nonneg_left (sq_nonneg q))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add,pow_add,pow_add,Real.sq_sqrt h,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq h1 _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h2 _) (sq_nonneg _))

theorem invWeight_le {f : E → E} {s : Finset E} {q A : ℝ} {a g : E → ℝ}
    (hs : Stable f s) (hq : 0 ≤ q) (hA : 0 ≤ A)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ A)
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ q^2+A^2 ≤ g i ^ 2 ∧ (f i = i → q + a i ≤ g i)) :
    invWeight f s q a ≤ ∏ i ∈ s, g i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|ne
    · have eq : configs f ∅ = {∅} := by ext t; simp [mem_configs,Stable]; rintro rfl i; simp
      simp [invWeight,eq]
    obtain ⟨C,sub,cn,hc,block⟩ := stable_block hs ne
    have rest : Stable f (s \ C) := by intro i; simp only [mem_sdiff,hs i,hc i]
    have small := ih (s \ C) (sdiff_ssubset sub cn) rest
      (fun i hi => ha i (mem_sdiff.mp hi).1) (fun i hi => hg i (mem_sdiff.mp hi).1)
    rw [invWeight_split sub cn hc block,← prod_sdiff sub]
    refine mul_le_mul small ?_ (add_nonneg (pow_nonneg hq _) (prod_nonneg fun i hi =>
      (ha i (sub hi)).1)) (prod_nonneg fun i hi => (hg i (mem_sdiff.mp hi).1).1)
    by_cases e : C.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp e
      have hi : f i = i := by simpa using (hc i).mpr (mem_singleton_self i)
      simpa using (hg i (sub (mem_singleton_self i))).2.2 hi
    · have h2 := card_pos.mpr cn
      have z : (∏ i ∈ C, a i) ≤ A^C.card := by
        rw [← prod_const]
        exact prod_le_prod₀ (fun i hi => (ha i (sub hi)).1) (fun i hi => (ha i (sub hi)).2)
      apply (add_le_add (le_refl _) z).trans
      apply (two_power_bound hq hA (by omega)).trans
      rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun i hi =>
        Real.sqrt_le_iff.mpr ⟨(hg i (sub hi)).1,(hg i (sub hi)).2.1⟩
end RT
