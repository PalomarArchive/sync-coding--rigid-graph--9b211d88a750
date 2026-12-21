module

public import RandomThresholds.StarTrials
public import RandomThresholds.UniformIsolates

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p : ℝ}

def hits (d : Bool) (u : Finset (Edge n)) (i : Fin n) := (u ∩ star d i).card
def leaves (d : Bool) (u : Finset (Edge n)) := univ.filter fun i => hits d u i = 1
def J (d : Bool) (u : Finset (Edge n)) := (leaves d u).card
def twoPlus (d : Bool) (u : Finset (Edge n)) := ∀ i, 2 ≤ hits d u i
def leafMoment (d : Bool) (n : ℕ) (p : ℝ) (k : ℕ) := binMoment (edges d n) p (J d) k
def leafMean (d : Bool) (n : ℕ) (p : ℝ) := (n:ℝ)*oneMass (b d*(n-1)) p

lemma mem_leaves {d : Bool} {u : Finset (Edge n)} {i : Fin n} :
    i ∈ leaves d u ↔ hits d u i = 1 := by simp [leaves]

lemma leaf_moment_sum (d : Bool) (n : ℕ) (p : ℝ) (k : ℕ) :
    leafMoment d n p k = ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
      prob (edges d n) p (fun u => S ⊆ leaves d u) :=
  moment_subsets _ _ _ _

theorem leaf_mean (d : Bool) (n : ℕ) (p : ℝ) :
    avg (edges d n) p (fun u => (J d u:ℝ)) = leafMean d n p := by
  have g (u : Finset (Edge n)) : (J d u:ℝ) = ∑ i, ind (hits d u i = 1) := by
    unfold J leaves
    rw [← sum_boole]
    apply sum_congr rfl
    intro i _
    by_cases h : hits d u i = 1 <;> simp [ind,h]
  simp_rw [g]
  rw [avg_sum _ _ _ (fun i u => ind (hits d u i = 1))]
  calc
    _ = ∑ _i : Fin n, oneMass (b d*(n-1)) p := by
      apply sum_congr rfl
      intro i _
      change prob (edges d n) p (fun u => (u ∩ star d i).card = 1) = _
      rw [prob_one p (star_sub d i),star_card]
    _ = _ := by simp [leafMean]

lemma ext_joint (d : Bool) (S : Finset (Fin n)) (p r : ℝ) (P : ℕ → Prop)
    (he : ∀ i ∈ S, prob (edges d n) p (fun u => P (u ∩ extStar d S i).card) = r) :
    prob (edges d n) p (fun u => ∀ i ∈ S, P (u ∩ extStar d S i).card) = r^S.card :=
  prob_all S p r (extStar d S) (fun i u => P (u ∩ extStar d S i).card)
    (fun i _ => ext_sub d S i)
    (fun _ _ _ hj ne => Disjoint.mono_right sdiff_subset (ext_disjoint d hj ne))
    (fun _ _ => reads_card _ P) he

lemma leaf_set_upper (d : Bool) (S : Finset (Fin n)) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    prob (edges d n) p (fun u => S ⊆ leaves d u) ≤
    (lowMass (b d*(n-S.card)) p)^S.card := by
  have e := ext_joint d S p (lowMass (b d*(n-S.card)) p) (· ≤ 1) (fun i hi => by
    rw [prob_low p (ext_sub d S i),ext_size d hi])
  apply le_trans _ e.le
  apply prob_mono _ _ hp
  intro u _ h i hi
  exact (card_le_card (inter_subset_inter (Subset.refl u) (show extStar d S i ⊆ star d i from
    sdiff_subset))).trans (mem_leaves.mp (h hi)).le

lemma leaf_set_lower (d : Bool) (S : Finset (Fin n)) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (1-p)^(S.card*(b d*S.card))*(oneMass (b d*(n-S.card)) p)^S.card ≤
    prob (edges d n) p (fun u => S ⊆ leaves d u) := by
  let M := internalKeys d S
  let N := S.biUnion (extStar d S)
  have sub : S.biUnion (star d) ⊆ edges d n := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact star_sub _ _ hi
  have hM : M ⊆ edges d n := sdiff_subset.trans sub
  have hN : N ⊆ edges d n := (all_ext_sub _ _).trans sub
  have hd : Disjoint M N := disjoint_left.mpr fun _ hi => (mem_sdiff.mp hi).2
  have hm : Reads M (fun u => Disjoint u M) := by
    intro u v e
    simp only [disjoint_left]
    grind
  have hn : Reads N (fun u => ∀ i ∈ S, (u ∩ extStar d S i).card = 1) :=
    reads_all S (f := extStar d S) (fun i _ => reads_card _ (· = 1))
  have e := prob_indep p hM hN hd hm hn
  rw [prob_avoid _ _ hM,ext_joint d S p (oneMass (b d*(n-S.card)) p) (· = 1)
    (fun i hi => by rw [prob_one p (ext_sub d S i),ext_size d hi])] at e
  have q := sub_nonneg.mpr hp.2
  have pp := hp.1
  have nn : 0 ≤ oneMass (b d*(n-S.card)) p := by unfold oneMass; positivity
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one q (sub_le_self _ pp) (int_size_le d S)) (pow_nonneg nn S.card))
  rw [← e]
  apply prob_mono _ _ hp
  intro u _ h i hi
  rw [mem_leaves,hits,ext_clean hi h.1]
  exact h.2 i hi

theorem leaf_bounds (d : Bool) (n k : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (1-p)^(k*(b d*k)) * ((n.choose k:ℝ)*(oneMass (b d*(n-k)) p)^k) ≤
      leafMoment d n p k ∧
    leafMoment d n p k ≤ (n.choose k:ℝ)*(lowMass (b d*(n-k)) p)^k := by
  rw [leaf_moment_sum]
  let T := powersetCard k (univ : Finset (Fin n))
  have eq (r : ℝ) : ∑ _S ∈ T, r = (n.choose k:ℝ)*r := by simp [T]
  constructor
  · rw [mul_left_comm,← eq]
    apply sum_le_sum
    intro S hS
    have h := leaf_set_lower d S hp
    rw [(mem_powersetCard.mp hS).2] at h
    exact h
  · rw [← eq]
    apply sum_le_sum
    intro S hS
    have h := leaf_set_upper d S hp
    rw [(mem_powersetCard.mp hS).2] at h
    exact h
end RT
