module

public import RandomThresholds.Independence
public import RandomThresholds.JointIsolates

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {E : Type*} [DecidableEq E] {s M : Finset E}

lemma reads_card (M : Finset E) (A : ℕ → Prop) :
    Reads M (fun u => A (u ∩ M).card) := by
  intro u v he
  have eq : u ∩ M = v ∩ M := by
    ext i; simp only [mem_inter]; grind
  dsimp only; rw [eq]

lemma prob_count (p : ℝ) (hs : M ⊆ s) (k : ℕ) :
    prob s p (fun u => (u ∩ M).card = k) =
      M.card.choose k * p^k * (1-p)^(M.card-k) := by
  rw [prob_local p hs (reads_card M (fun j => j = k))]
  have e : prob M p (fun u => (u ∩ M).card = k) = prob M p (fun u => u.card = k) := by
    apply prob_congr
    intro u hu
    rw [inter_eq_left.mpr hu]
  rw [e]
  have he : M.powerset.filter (fun u => u.card = k) = powersetCard k M := by
    ext u; simp [mem_powersetCard]
  calc
    _ = ∑ u ∈ powersetCard k M, wt M p u := by
      rw [← he,sum_filter]
      apply sum_congr rfl
      intro u _
      by_cases h : u.card = k <;> simp [ind,h]
    _ = ∑ _u ∈ powersetCard k M, p^k * (1-p)^(M.card-k) := by
      apply sum_congr rfl
      intro u hu
      rw [wt,(mem_powersetCard.mp hu).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,mul_assoc]

def oneMass (m : ℕ) (p : ℝ) := (m:ℝ)*p*(1-p)^(m-1)
def lowMass (m : ℕ) (p : ℝ) := (1-p)^m + oneMass m p

lemma prob_one (p : ℝ) (hs : M ⊆ s) :
    prob s p (fun u => (u ∩ M).card = 1) = oneMass M.card p := by
  simp [prob_count p hs,oneMass]

lemma prob_low (p : ℝ) (hs : M ⊆ s) :
    prob s p (fun u => (u ∩ M).card ≤ 1) = lowMass M.card p := by
  have e : prob s p (fun u => (u ∩ M).card ≤ 1) =
      prob s p (fun u => (u ∩ M).card = 0) + prob s p (fun u => (u ∩ M).card = 1) := by
    unfold prob avg
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    dsimp only
    by_cases h : (u ∩ M).card = 0
    · simp [ind,h]
    by_cases g : (u ∩ M).card = 1
    · simp [ind,g]
    simp [ind,h,g,show ¬ (u ∩ M).card ≤ 1 by omega]
  rw [e,prob_count p hs 0,prob_one p hs]
  simp [lowMass]

lemma reads_all {I : Type*} (S : Finset I) {f : I → Finset E}
    {A : I → Finset E → Prop} (h : ∀ i ∈ S, Reads (f i) (A i)) :
    Reads (S.biUnion f) (fun u => ∀ i ∈ S, A i u) := by
  intro u v eq
  exact forall_congr' fun i => forall_congr' fun hi =>
    h i hi u v (fun j hj => eq j (mem_biUnion.mpr ⟨i,hi,hj⟩))

lemma prob_all {I : Type*} [DecidableEq I] (S : Finset I) (p r : ℝ) (f : I → Finset E)
    (A : I → Finset E → Prop)
    (hM : ∀ i ∈ S, f i ⊆ s) (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (f i) (f j))
    (ha : ∀ i ∈ S, Reads (f i) (A i)) (he : ∀ i ∈ S, prob s p (A i) = r) :
    prob s p (fun u => ∀ i ∈ S, A i u) = r^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [prob,ind,avg_const]
  | @insert i S hi ih =>
    have hh := mem_insert_self i S
    have sub : ∀ j ∈ S, j ∈ insert i S := fun _ h => mem_insert_of_mem h
    have h1 : S.biUnion f ⊆ s := by
      intro x hx
      obtain ⟨j,hj,g⟩ := mem_biUnion.mp hx
      exact hM _ (sub j hj) g
    have dis : Disjoint (f i) (S.biUnion f) := by
      rw [disjoint_biUnion_right]
      exact fun j hj => hd i hh j (sub _ hj) (by grind)
    have a := fun j hj => ha j (sub j hj)
    have b := ih (fun j hj => hM j (sub _ hj)) (fun j hj k hk => hd j (sub _ hj) k (sub _ hk))
      a (fun j hj => he j (sub _ hj))
    simp only [forall_mem_insert]
    rw [prob_indep p (hM i hh) h1 dis (ha i hh) (reads_all S a),he i hh,b,
      card_insert_of_notMem hi,pow_succ']

variable {n : ℕ} {d : Bool} {S : Finset (Fin n)} {i j : Fin n}

def extStar (d : Bool) (S : Finset (Fin n)) (i : Fin n) :=
  star d i \ (S.erase i).biUnion (star d)

def internalKeys (d : Bool) (S : Finset (Fin n)) :=
  (S.biUnion (star d)) \ S.biUnion (extStar d S)

lemma ext_sub (d : Bool) (S : Finset (Fin n)) (i : Fin n) :
    extStar d S i ⊆ edges d n := sdiff_subset.trans (star_sub d i)

lemma ext_size (d : Bool) (hi : i ∈ S) : (extStar d S i).card = b d * (n-S.card) := by
  have h := star_meets d (S.erase i) (notMem_erase i S)
  rw [card_erase_of_mem hi] at h
  have gt := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
  have g := card_le_univ S
  rw [Fintype.card_fin] at g
  unfold extStar
  have e := card_sdiff_add_card_inter (star d i) ((S.erase i).biUnion (star d))
  rw [h,star_card] at e
  cases d <;> norm_num [b] at e ⊢ <;> omega

lemma ext_disjoint (d : Bool) (hj : j ∈ S) (ne : i ≠ j) :
    Disjoint (extStar d S i) (star d j) := by
  apply disjoint_left.mpr
  intro e he hj'
  exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne.symm,hj⟩,hj'⟩)

lemma all_ext_sub (d : Bool) (S : Finset (Fin n)) :
    S.biUnion (extStar d S) ⊆ S.biUnion (star d) := by
  intro e he
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
  exact mem_biUnion.mpr ⟨i,hi,(mem_sdiff.mp h).1⟩

lemma int_size_le (d : Bool) (S : Finset (Fin n)) :
    (internalKeys d S).card ≤ S.card * (b d * S.card) := by
  have h : (S.biUnion (extStar d S)).card = S.card*(b d*(n-S.card)) := by
    rw [card_biUnion]
    · calc
        _ = ∑ _i ∈ S, b d*(n-S.card) := sum_congr rfl fun _ hi => ext_size d hi
        _ = _ := by simp
    · intro i hi j hj ne
      exact Disjoint.mono_right sdiff_subset (ext_disjoint d hj ne)
  have e := incident_card d S
  have g : (S.biUnion (star d)).card ≤ S.card*(b d * n) :=
    (Nat.le_add_right _ _).trans (e.le.trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))))
  rw [internalKeys,card_sdiff_of_subset (all_ext_sub d S),h]
  apply Nat.sub_le_iff_le_add.mpr
  apply g.trans
  rw [← Nat.left_distrib,← Nat.left_distrib,Nat.add_sub_of_le (by simpa using card_le_univ S)]

lemma ext_clean {u : Finset (Edge n)} (hi : i ∈ S) (hd : Disjoint u (internalKeys d S)) :
    u ∩ star d i = u ∩ extStar d S i := by
  ext e
  simp only [mem_inter]
  refine ⟨fun g => ⟨g.1,?_⟩,fun g => ⟨g.1,(mem_sdiff.mp g.2).1⟩⟩
  have h : e ∈ S.biUnion (extStar d S) := by
    by_contra bad
    exact disjoint_left.mp hd g.1 (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,g.2⟩,bad⟩)
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp h
  by_cases ne : j = i
  · exact ne ▸ h
  · exact (disjoint_left.mp (ext_disjoint d hi ne) h g.2).elim
end RT
