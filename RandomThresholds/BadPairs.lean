module

public import RandomThresholds.Independence
public import RandomThresholds.Digons
public import RandomThresholds.MovedKeys

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {a c : Fin n}

def arcs (a c : Fin n) : Finset (Edge n) := {(a,c),(c,a)}
def others (a c : Fin n) := star true c \ arcs a c
def BadPair (R : Network (Fin n)) (i : Edge n) :=
  BadDigon R i.1 i.2 ∨ BadDigon R i.2 i.1
def Zset (R : Network (Fin n)) := (edges false n).filter (BadPair R)
def Z (R : Network (Fin n)) := (Zset R).card

lemma arcs_swap (a c : Fin n) : arcs c a = arcs a c := by ext; simp [arcs,or_comm]

lemma arcs_sub (ne : a ≠ c) : arcs a c ⊆ star true c := by
  intro i h
  simp [arcs] at h
  rcases h with rfl|rfl <;> simp [star,edges,ne,ne.symm]

lemma arcs_size (ne : a ≠ c) : (arcs a c).card = 2 := by
  simp [arcs,ne]

lemma others_sub (a c : Fin n) : others a c ⊆ edges true n :=
  sdiff_subset.trans (star_sub true c)

lemma others_size (ne : a ≠ c) : (others a c).card = 2*(n-2) := by
  rw [others,card_sdiff_of_subset (arcs_sub ne),star_card,arcs_size ne]
  simp only [b,ite_true]
  omega

lemma others_disjoint (a c : Fin n) : Disjoint (others a c) (arcs a c) := by
  exact disjoint_left.mpr (fun _ hi => (mem_sdiff.mp hi).2)

lemma others_cross (ne : a ≠ c) : Disjoint (others a c) (others c a) := by
  apply disjoint_left.mpr
  rintro ⟨i,j⟩
  simp [others,arcs,star]
  grind

lemma bad_digon_iff (ne : a ≠ c) (u : Finset (Edge n)) :
    BadDigon (net true u) a c ↔ others a c ⊆ u ∧ Disjoint u (arcs a c) := by
  constructor
  · rintro ⟨_,h1,h2,h⟩
    have x := absent h1 ne
    have y := absent h2 ne.symm
    constructor
    · rintro ⟨i,j⟩ hi
      simp [others,arcs,star,edges] at hi
      have s : i ≠ j := by grind
      rcases (show i = c ∨ j = c by grind) with rfl|rfl
      · exact (h j s.symm (by grind)).1.2
      · exact (h i s (by grind)).2.2
    · rw [disjoint_left]
      simp [arcs]
      grind
  · rintro ⟨h,d⟩
    refine ⟨ne,fun g => disjoint_left.mp d g.2 (by simp [key,arcs]),
      fun g => disjoint_left.mp d g.2 (by simp [key,arcs]),?_⟩
    intro v hc ha
    constructor
    · refine ⟨hc.symm,h ?_⟩
      simp [others,star,arcs,key,edges,hc.symm,ha,ne.symm]
    · refine ⟨hc,h ?_⟩
      simp [others,star,arcs,key,edges,hc,ha,ne.symm]

theorem endpoint_probability (ne : a ≠ c) (p : ℝ) :
    law true n p (fun R => BadDigon R a c) = p^(2*(n-2))*(1-p)^2 := by
  unfold law
  simp_rw [bad_digon_iff ne]
  rw [prob_cylinder p (others_sub a c) ((arcs_sub ne).trans (star_sub true c))
    (others_disjoint a c),others_size ne,arcs_size ne]

theorem both_endpoint_probability (ne : a ≠ c) (p : ℝ) :
    law true n p (fun R => BadDigon R a c ∧ BadDigon R c a) =
    (p^(2*(n-2)))^2*(1-p)^2 := by
  let U := others a c ∪ others c a
  have sub := union_subset (others_sub a c) (others_sub c a)
  have dis : Disjoint U (arcs a c) := disjoint_union_left.mpr
    ⟨others_disjoint a c,by rw [← arcs_swap a c]; exact others_disjoint c a⟩
  have eq : law true n p (fun R => BadDigon R a c ∧ BadDigon R c a) =
      prob (edges true n) p (fun u => U ⊆ u ∧ Disjoint u (arcs a c)) := by
    apply prob_congr
    intro u _
    simp only [bad_digon_iff ne,bad_digon_iff ne.symm,arcs_swap c a,U,union_subset_iff]
    tauto
  rw [eq,prob_cylinder p sub ((arcs_sub ne).trans (star_sub true c)) dis,
    card_union_of_disjoint (others_cross ne),others_size ne,others_size ne.symm,
    arcs_size ne,pow_add,sq (p^_)]

def endpointProb (n : ℕ) (p : ℝ) := p^(2*(n-2))
def pairProb (n : ℕ) (p : ℝ) := (1-p)^2*(2*endpointProb n p - (endpointProb n p)^2)

theorem pair_probability {i : Edge n} (hi : i ∈ edges false n) (p : ℝ) :
    law true n p (fun R => BadPair R i) = pairProb n p := by
  have ne := edge_ne hi
  unfold law BadPair
  rw [prob_or_eq _ _ (fun u => BadDigon (net true u) i.1 i.2) (fun u => BadDigon (net true u) i.2 i.1)]
  change law true n p (fun R => BadDigon R i.1 i.2) + law true n p (fun R => BadDigon R i.2 i.1) -
    law true n p (fun R => BadDigon R i.1 i.2 ∧ BadDigon R i.2 i.1) = _
  rw [endpoint_probability ne,endpoint_probability ne.symm,both_endpoint_probability ne]
  unfold pairProb endpointProb
  ring

theorem mean_bad_pairs (n : ℕ) (p : ℝ) :
    avg (edges true n) p (fun u => (Z (net true u):ℝ)) = (n.choose 2:ℝ)*pairProb n p := by
  have g (u : Finset (Edge n)) :
      (Z (net true u) : ℝ) = ∑ i ∈ edges false n, ind (BadPair (net true u) i) := by
    unfold Z Zset ind
    rw [sum_boole]
  simp_rw [g]
  rw [avg_sum _ _ _ (fun i u => ind (BadPair (net true u) i))]
  calc
    _ = ∑ _i ∈ edges false n, pairProb n p := sum_congr rfl fun _ hi => pair_probability hi _
    _ = _ := by simp [edges_G]

theorem no_bad_iff_zero (R : Network (Fin n)) : NoBad R ↔ Z R = 0 := by
  rw [Z,card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h i hi
    rcases (mem_filter.mp hi).2 with e|e
    · exact h ⟨_,_,e⟩
    · exact h ⟨_,_,e⟩
  · rintro h ⟨a,c,e⟩
    rcases lt_or_gt_of_ne e.1 with lt|gt
    · exact h (a,c) (mem_filter.mpr ⟨by simp [edges,lt],Or.inl e⟩)
    · exact h (c,a) (mem_filter.mpr ⟨by simp [edges,gt],Or.inr e⟩)
end RT
