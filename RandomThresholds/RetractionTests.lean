module

public import RandomThresholds.RetractionFibers

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {f : Fin n → Fin n} {u : Finset (Edge n)}

def mapKey (f : Fin n → Fin n) (e : Edge n) := key false (f e.1) (f e.2)

lemma mapKey_key (f : Fin n → Fin n) (i j : Fin n) :
    mapKey f (key false i j) = key false (f i) (f j) := by
  rcases le_total i j with e|e
  · simp [mapKey,key,e]
  · simp [mapKey,key,e,min_comm,max_comm]

lemma key_swap (i j : Fin n) : key false j i = key false i j := by
  simp [key,min_comm,max_comm]

lemma pres_key (h : Pres (net false u) f) {e : Edge n} (he : e ∈ edges false n)
    (hu : e ∈ u) : mapKey f e ∈ u :=
  (h (show net false u e.1 e.2 from ⟨edge_ne he,by rwa [edge_key he]⟩)).2

lemma test_source {y v : Fin n} (hy : y ∈ targets f) (hv : v ∈ fixed f) :
    ∃ a, a ∈ edges false n ∧ a ∉ inside (fixed f) ∧ mapKey f a = key false y v := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have h : x ∉ fixed f := fun h => mem_moved.mp hx (mem_fixed.mp h)
  have ne : x ≠ v := fun e => h (e.symm ▸ hv)
  exact ⟨key false x v,key_mem false ne,fun he => h ((key_inside ne).mp he).1,
    by rw [mapKey_key,mem_fixed.mp hv]⟩

lemma test_witness (i : Edge n) (hi : i ∈ targetTests f) :
    ∃ a, a ∈ edges false n ∧ a ∉ inside (fixed f) ∧ mapKey f a = i := by
  obtain ⟨e,g⟩ := mem_sdiff.mp hi
  obtain ⟨t,l,r⟩ := mem_inside.mp e
  by_cases h : i.1 ∈ targets f
  · simpa only [edge_key t] using test_source h r
  · have h' : i.2 ∈ targets f := by
      by_contra b
      exact g (mem_inside.mpr ⟨t,mem_sdiff.mpr ⟨l,h⟩,mem_sdiff.mpr ⟨r,b⟩⟩)
    have a := test_source h' l
    rwa [key_swap i.1 i.2,edge_key t] at a

lemma implication_mass {E : Type*} [DecidableEq E] {s : Finset E} {i j : E} (p : ℝ)
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    prob s p (fun u => i ∈ u → j ∈ u) = 1-p*(1-p) := by
  have g := prob_cylinder p (singleton_subset_iff.mpr hi) (singleton_subset_iff.mpr hj)
    (by simp [ne])
  rw [card_singleton,card_singleton,pow_one,pow_one] at g
  rw [← g,← prob_not]
  apply prob_congr
  intro u _
  simp [singleton_subset_iff]

lemma implication_reads {E : Type*} [DecidableEq E] (i j : E) :
    Reads {i,j} (fun u => i ∈ u → j ∈ u) := by
  intro u v h
  exact imp_congr (h i (by simp)) (h j (by simp))

theorem targetTests_bound (f : Fin n → Fin n) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    prob (edges false n) p (fun u => Pres (net false u) f) ≤
      (1-p*(1-p))^(targetTests f).card := by
  let S := targetTests f
  have ex : ∀ i, ∃ a, i ∈ S → a ∈ edges false n ∧ a ∉ inside (fixed f) ∧ mapKey f a = i := by
    intro i
    by_cases h : i ∈ S
    · obtain ⟨a,g⟩ := test_witness i h
      exact ⟨a,fun _ => g⟩
    · exact ⟨i,fun e => (h e).elim⟩
  choose a ha using ex
  have sub : S ⊆ inside (fixed f) := sdiff_subset
  have se := sub.trans (inside_sub _)
  let M := fun i => ({a i,i} : Finset (Edge n))
  let A := fun i (u : Finset (Edge n)) => a i ∈ u → i ∈ u
  have ms : ∀ i ∈ S, M i ⊆ edges false n := fun i hi =>
    insert_subset_iff.mpr ⟨(ha i hi).1,singleton_subset_iff.mpr (se hi)⟩
  have md : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (M i) (M j) := by
    intro i hi j hj ne
    have g : a i ≠ a j := fun he => ne (by rw [← (ha i hi).2.2,← (ha j hj).2.2,he])
    have h : a i ≠ j := fun e => (ha i hi).2.1 (e.symm ▸ sub hj)
    have k : i ≠ a j := fun e => (ha j hj).2.1 (e ▸ sub hi)
    simp [M,disjoint_left]; grind
  have e := prob_all S p (1-p*(1-p)) M A ms md (fun i _ => implication_reads _ _)
    (fun i hi => implication_mass p (ha i hi).1 (se hi) (fun e => (ha i hi).2.1 (e.symm ▸ sub hi)))
  rw [← e]
  apply prob_mono _ _ hp
  intro u _ h i hi hx
  have b := pres_key h (ha i hi).1 hx
  rwa [(ha i hi).2.2] at b
end RT
