module

public import RandomThresholds.DirectedTransfer
public import RandomThresholds.GraphBelow

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {i j : Fin n} {u : Finset (Edge n)}

def orient (out : Bool) (i j : Fin n) : Edge n := if out then (i,j) else (j,i)
def alternatives (out : Bool) (i j : Fin n) :=
  ((univ.erase i).erase j).image fun k => orient out k j

def stranded (out : Bool) (i j : Fin n) (u : Finset (Edge n)) :=
  i ≠ j ∧ orient out i j ∈ u ∧ Disjoint u (others j i ∪ alternatives out i j)

lemma alternatives_size (out : Bool) (ne : i ≠ j) :
    (alternatives out i j).card = n-2 := by
  have inj : Function.Injective (fun k => orient out k j) := by
    intro a b e
    cases out <;> simpa [orient] using e
  rw [alternatives,card_image_of_injective _ inj,card_erase_of_mem (by simp [ne.symm]),
    card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  omega

lemma alternatives_sub (out : Bool) (i j : Fin n) :
    alternatives out i j ⊆ others i j := by
  intro x hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  simp only [mem_erase] at hk
  cases out <;> simp [orient,others,arcs,star,edges,hk.1,hk.1.symm,hk.2.1]

lemma orient_mem (out : Bool) (i j : Fin n) : orient out i j ∈ arcs i j := by
  cases out <;> simp [orient,arcs]

lemma stranded_cover (hc : Core (net true u)) (h : hits true u i = 1) :
    ∃ out j, stranded out i j u := by
  obtain ⟨⟨a,c⟩,eq⟩ := card_eq_one.mp h
  have e : (a,c) ∈ u ∩ star true i := by rw [eq]; simp
  obtain ⟨hu,hk⟩ := mem_inter.mp e
  obtain ⟨he,hi⟩ := mem_filter.mp hk
  have ac : a ≠ c := edge_ne he
  obtain ⟨out,j,ij,eq'⟩ : ∃ out j, i ≠ j ∧ (a,c) = orient out i j := by
    change a = i ∨ c = i at hi
    rcases hi with rfl|rfl
    · exact ⟨true,c,ac,rfl⟩
    · exact ⟨false,a,ac.symm,rfl⟩
  rw [eq'] at hu eq
  have uni (e) (h1 : e ∈ u) (h2 : e ∈ star true i) : e = orient out i j :=
    mem_singleton.mp (eq ▸ (show e ∈ u ∩ star true i from mem_inter.mpr ⟨h1,h2⟩))
  refine ⟨out,j,ij,hu,disjoint_left.mpr ?_⟩
  intro x hx hx'
  rcases mem_union.mp hx' with ho|ha
  · obtain ⟨hs,hn⟩ := mem_sdiff.mp ho
    rw [uni _ hx hs,arcs_swap] at hn
    exact hn (orient_mem _ _ _)
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
  obtain ⟨kj,ki,_⟩ := by simpa only [mem_erase] using hk
  have l (z) (hz : net true u i z) : (i,z) = orient out i j :=
    uni (i,z) hz.2 (by simp [star,edges,hz.1])
  have r (z) (hz : net true u z i) : (z,i) = orient out i j :=
    uni (z,i) hz.2 (by simp [star,edges,hz.1])
  apply dominated_not_core net_loop (Ne.symm ki) _ hc
  cases out
  · constructor
    · intro z hz
      have g := l z hz
      simp [orient,ij] at g
    · intro z hz
      have g : z = j := congrArg Prod.fst (r z hz)
      subst z
      exact ⟨Ne.symm kj,hx⟩
  · constructor
    · intro z hz
      have g : z = j := congrArg Prod.snd (l z hz)
      subst z
      exact ⟨kj,hx⟩
    · intro z hz
      have g := r z hz
      simp [orient,ij] at g

lemma stranded_bound {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (out : Bool) (i j : Fin n) :
    prob (edges true n) p (stranded out i j) ≤ p * (1-p)^(3*(n-2)) := by
  by_cases ij : i = j
  · subst j
    simpa [stranded,prob,ind,avg] using mul_nonneg hp.1
      (pow_nonneg (sub_nonneg.mpr hp.2) (3*(n-2)))
  have a := alternatives_sub out i j
  have s : {orient out i j} ⊆ arcs i j := singleton_subset_iff.mpr (orient_mem _ _ _)
  have e := s.trans ((arcs_sub ij).trans (star_sub true j))
  have f := union_subset (others_sub j i) (a.trans (others_sub i j))
  have d : Disjoint {orient out i j} (others j i ∪ alternatives out i j) := by
    rw [disjoint_union_right]
    exact ⟨Disjoint.mono_left s (by rw [arcs_swap]; exact (others_disjoint j i).symm),
      Disjoint.mono s a (others_disjoint i j).symm⟩
  have g := prob_cylinder p e f d
  rw [card_union_of_disjoint (Disjoint.mono_right a (others_cross (Ne.symm ij))),
    alternatives_size out ij,others_size (Ne.symm ij),card_singleton,pow_one,
    show 2*(n-2)+(n-2) = 3*(n-2) by omega] at g
  unfold stranded
  exact (prob_mono _ _ hp (B := fun u => {orient out i j} ⊆ u ∧
    Disjoint u (others j i ∪ alternatives out i j))
    fun _ _ h => ⟨singleton_subset_iff.mpr h.2.1,h.2.2⟩).trans g.le

def rareCore {n : ℕ} (u : Finset (Edge n)) := Core (net true u) ∧ ¬twoPlus true u

theorem rare_core_bound (hn : 2 ≤ n) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    prob (edges true n) p rareCore ≤ 2*(n:ℝ)^2*p*(1-p)^(3*(n-2)) := by
  have e := cover_bound (edges true n) hp (univ : Finset (Bool × Fin n × Fin n))
    rareCore (fun a => stranded a.1 a.2.1 a.2.2) (p*(1-p)^(3*(n-2))) (by
      rintro u _ ⟨hc,h⟩
      unfold twoPlus at h
      push Not at h
      obtain ⟨i,hi⟩ := h
      have h0 := core_hits_pos hn hc i
      obtain ⟨out,j,e⟩ := stranded_cover hc (show hits true u i = 1 by omega)
      exact ⟨(out,i,j),mem_univ _,e⟩) (fun _ _ => stranded_bound hp _ _ _)
  simp only [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_ofNat] at e
  apply e.trans
  exact le_of_eq (by ring)
end RT
