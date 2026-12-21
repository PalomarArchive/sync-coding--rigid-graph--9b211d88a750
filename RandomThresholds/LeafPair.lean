module

public import RandomThresholds.LeafLower

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {E : Type*} [DecidableEq E] {s M N T : Finset E}

lemma reads_and {A B : Finset E → Prop} (ha : Reads M A) (hb : Reads N B) :
    Reads (M ∪ N) (fun u => A u ∧ B u) := by
  intro u v h
  exact and_congr (ha u v fun i hi => h i (mem_union_left _ hi))
    (hb u v fun i hi => h i (mem_union_right _ hi))

lemma prob_three_counts (p : ℝ) (hm : M ⊆ s) (hn : N ⊆ s) (ht : T ⊆ s)
    (e : Disjoint M N) (f : Disjoint T (M ∪ N)) (i k : ℕ) :
    prob s p (fun u => (u ∩ T).card = i ∧ (u ∩ M).card = k ∧ (u ∩ N).card = k) =
    prob s p (fun u => (u ∩ T).card = i) *
      (prob s p (fun u => (u ∩ M).card = k) * prob s p (fun u => (u ∩ N).card = k)) := by
  have a := reads_card M (fun j => j = k)
  have b := reads_card N (fun j => j = k)
  rw [prob_indep p ht (union_subset hm hn) f (reads_card T (fun j => j = i)) (reads_and a b),
    prob_indep p hm hn e a b]

lemma hit_split (u A B : Finset E) :
    (u ∩ A).card = (u ∩ (A ∩ B)).card + (u ∩ (A \ B)).card := by
  rw [← card_union_of_disjoint]
  · congr 1; ext; simp; grind
  · rw [disjoint_left]; simp; grind

lemma joint_one (p : ℝ) (hm : M ⊆ s) (hn : N ⊆ s)
    {m a : ℕ} (h1 : M.card = m) (h2 : N.card = m) (h3 : (M ∩ N).card = a) :
    prob s p (fun u => (u ∩ M).card = 1 ∧ (u ∩ N).card = 1) =
    (1-p)^a * (oneMass (m-a) p)^2 + oneMass a p * ((1-p)^(m-a))^2 := by
  let A := fun i k : ℕ => fun u => (u ∩ (M ∩ N)).card = i ∧
    (u ∩ (M \ N)).card = k ∧ (u ∩ (N \ M)).card = k
  have e : prob s p (fun u => (u ∩ M).card = 1 ∧ (u ∩ N).card = 1) =
      prob s p (fun u => A 0 1 u ∨ A 1 0 u) := by
    apply prob_congr
    intro u _
    rw [hit_split u M N, hit_split u N M, inter_comm N M]
    unfold A
    omega
  have z : prob s p (fun u => A 0 1 u ∧ A 1 0 u) = 0 := by
    unfold prob avg
    apply sum_eq_zero
    intro u _
    have neg : ¬ (A 0 1 u ∧ A 1 0 u) := by unfold A; omega
    simp [ind,neg]
  have hm' : M \ N ⊆ s := sdiff_subset.trans hm
  have hn' : N \ M ⊆ s := sdiff_subset.trans hn
  have ht : M ∩ N ⊆ s := inter_subset_left.trans hm
  have eq := prob_three_counts p hm' hn' ht
    (by simp [disjoint_left]; grind) (by simp [disjoint_left]; grind)
  have cm : (M \ N).card = m-a := by
    rw [show M \ N = M \ (M ∩ N) by ext; simp,card_sdiff_of_subset inter_subset_left,h1,h3]
  have cn : (N \ M).card = m-a := by
    rw [show N \ M = N \ (M ∩ N) by ext; simp,card_sdiff_of_subset inter_subset_right,h2,h3]
  rw [e,prob_or_eq,z,sub_zero,show prob s p (A 0 1) = _ from eq 0 1,
    show prob s p (A 1 0) = _ from eq 1 0,prob_one p hm',prob_one p hn',prob_one p ht,
    prob_count p ht 0,prob_count p hm' 0,prob_count p hn' 0,h3,cm,cn]
  simp [sq]

theorem leaf_pair (d : Bool) {n : ℕ} {i j : Fin n} (ne : i ≠ j) (p : ℝ) :
    prob (edges d n) p (fun u => hits d u i = 1 ∧ hits d u j = 1) =
      (1-p)^(b d) * (oneMass (b d*(n-2)) p)^2 +
      oneMass (b d) p * ((1-p)^(b d*(n-2)))^2 := by
  have eq : b d*(n-1)-b d = b d*(n-2) := by cases d <;> norm_num [b] <;> omega
  simpa only [eq,hits] using joint_one p (star_sub d i) (star_sub d j) (star_card d i)
    (star_card d j) (star_pair d ne)
end RT
