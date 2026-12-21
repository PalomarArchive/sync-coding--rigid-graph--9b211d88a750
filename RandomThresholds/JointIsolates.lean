module

public import RandomThresholds.Poisson

@[expose] public section
noncomputable section
namespace RT
open Finset Filter Topology Real
open scoped Classical

lemma moment_subsets {E I : Type*} [Fintype I] (s : Finset E) (p : ℝ)
    (V : Finset E → Finset I) (k : ℕ) :
    binMoment s p (fun u => (V u).card) k =
      ∑ S ∈ powersetCard k (univ : Finset I), prob s p (fun u => S ⊆ V u) := by
  have h (u : Finset E) :
      ((V u).card.choose k : ℝ) =
      ∑ S ∈ powersetCard k (univ : Finset I), ind (S ⊆ V u) := by
    have eq : (powersetCard k (univ : Finset I)).filter (· ⊆ V u) = powersetCard k (V u) := by
      ext S
      simp [mem_powersetCard,and_comm]
    have e := sum_boole (R := ℝ) (fun S => S ⊆ V u) (powersetCard k univ)
    rw [eq,card_powersetCard] at e
    rw [← e]
    apply sum_congr rfl
    intro S _
    by_cases h : S ⊆ V u <;> simp [ind,h]
  unfold binMoment
  simp_rw [h]
  exact avg_sum s p _ (fun S u => ind (S ⊆ V u))

variable {n : ℕ}

lemma star_pair (d : Bool) {i j : Fin n} (h : i ≠ j) :
    (star d i ∩ star d j).card = b d := by
  cases d
  · have eq : star false i ∩ star false j = {key false i j} := by
      ext ⟨u,v⟩
      simp [star,edges,key,min_def,max_def]
      grind
    rw [eq]; simp [b]
  · have eq : star true i ∩ star true j = {(i,j),(j,i)} := by
      ext ⟨u,v⟩
      simp [star,edges]
      grind
    rw [eq]
    have ne : (i,j) ≠ (j,i) := by simp [h]
    simp [b,ne]

lemma star_meets (d : Bool) (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S) :
    (star d i ∩ S.biUnion (star d)).card = S.card * b d := by
  rw [inter_biUnion,card_biUnion]
  · calc
      _ = ∑ _j ∈ S, b d := sum_congr rfl (fun j hj => star_pair d (by grind))
      _ = _ := by simp
  · intro j hj k hk hne
    change j ∈ S at hj
    change k ∈ S at hk
    apply disjoint_left.mpr
    rintro ⟨a,c⟩
    simp [star]
    grind

/-- Count keys touching at least one of the selected vertices. -/
lemma incident_card (d : Bool) (S : Finset (Fin n)) :
    (S.biUnion (star d)).card + S.card.choose 2 * b d = S.card * (b d * (n-1)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have h := card_union_add_card_inter (star d i) (S.biUnion (star d))
    rw [star_meets d S hi,star_card] at h
    rw [biUnion_insert,card_insert_of_notMem hi,Nat.choose_succ_succ,Nat.choose_one_right,
      add_mul,add_mul,one_mul]
    have h2 : (S.biUnion (star d)).card + S.card.choose (Nat.succ 1) * b d = S.card * (b d * (n-1)) := ih
    linarith only [h,h2]

def isoSet (d : Bool) (u : Finset (Edge n)) : Finset (Fin n) :=
  univ.filter fun a => Alone d a u
def isoNumber (d : Bool) (u : Finset (Edge n)) : ℕ := (isoSet d u).card

lemma iso_iff {d : Bool} {u : Finset (Edge n)} (a : Fin n) :
    a ∈ isoSet d u ↔ Isolate (net d u) a := by
  rw [isoSet,mem_filter]
  refine ⟨fun h => alone_iso h.2,fun h => ⟨mem_univ _,?_⟩⟩
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ e he
  obtain ⟨hs,ha⟩ := mem_filter.mp he
  have xy : x ≠ y := by
    cases d <;> simp [edges] at hs
    · exact hs.ne
    · exact hs
  have g : net d u x y := by
    refine ⟨xy,?_⟩
    cases d
    · simp [edges] at hs
      simpa [key,hs.le] using e
    · exact e
  change x = a ∨ y = a at ha
  rcases ha with rfl|rfl
  · exact (h y).1 g
  · exact (h x).2 g

lemma few_iff {d : Bool} {u : Finset (Edge n)} :
    FewIsolates (net d u) ↔ isoNumber d u ≤ 1 := by
  unfold isoNumber FewIsolates
  rw [card_le_one]
  simp only [iso_iff]
  exact ⟨fun h a ha c hc => h a c ha hc, fun h a c ha hc => h a ha c hc⟩

lemma joint_iso_prob (d : Bool) (p : ℝ) (S : Finset (Fin n)) :
    prob (edges d n) p (fun u => S ⊆ isoSet d u) = (1-p)^(S.biUnion (star d)).card := by
  have sub : S.biUnion (star d) ⊆ edges d n := by
    intro e he
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp he
    exact star_sub d a ha
  rw [← prob_avoid _ _ sub]
  apply prob_congr
  intro u _
  rw [disjoint_biUnion_right]
  exact ⟨fun h i hi => (mem_filter.mp (h hi)).2, fun h i hi => mem_filter.mpr ⟨mem_univ _,h i hi⟩⟩

theorem iso_bin_moment (d : Bool) (n k : ℕ) {p : ℝ} (hp : p < 1) :
    binMoment (edges d n) p (isoNumber d) k =
      (n.choose k : ℝ) * (isoProb d n p)^k / (1-p)^(k.choose 2 * b d) := by
  unfold isoNumber
  rw [moment_subsets]
  let S := powersetCard k (univ : Finset (Fin n))
  calc
    _ = ∑ _T ∈ S, (isoProb d n p)^k / (1-p)^(k.choose 2 * b d) := by
      apply sum_congr rfl
      intro T hT
      have eq := (mem_powersetCard.mp hT).2
      rw [joint_iso_prob,eq_div_iff (pow_pos (sub_pos.mpr hp) _).ne',← pow_add,isoProb,← pow_mul]
      have h := incident_card d T
      rw [eq] at h
      rw [h,mul_comm k]
    _ = _ := by simp [S,mul_div_assoc]
end RT
