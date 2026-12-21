module

public import RandomThresholds.CliqueDeficit

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n B : ℕ} {f : Fin n → Fin n} {u : Finset (Edge n)}

def nbrs (R : Network (Fin n)) (x : Fin n) := univ.filter (R x)
def DegreeLimit (R : Network (Fin n)) := ∀ x, 5*(nbrs R x).card ≤ 4*n


lemma key_inj (i : Fin n) : Function.Injective (key false i) := by
  intro j k h
  by_contra e
  exact key_ne (Ne.symm e) h

lemma nbrs_hits (u : Finset (Edge n)) (i : Fin n) :
    (nbrs (net false u) i).card = hits false u i := by
  have eq : (nbrs (net false u) i).image (key false i) = u ∩ star false i := by
    ext e
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have a := (mem_filter.mp hj).2
      exact mem_inter.mpr ⟨a.2,key_star a.1⟩
    · intro h
      obtain ⟨a,b⟩ := mem_inter.mp h
      obtain ⟨he,hi⟩ := mem_filter.mp b
      have g : net false u e.1 e.2 := ⟨edge_ne he,by rwa [edge_key he]⟩
      rcases hi with rfl|rfl
      · exact mem_image.mpr ⟨e.2,mem_filter.mpr ⟨mem_univ _,g⟩,edge_key he⟩
      · exact mem_image.mpr ⟨e.1,mem_filter.mpr ⟨mem_univ _,net_symm _ _ g⟩,
          (key_swap _ _).trans (edge_key he)⟩
  rw [← card_image_of_injective _ (key_inj i),eq]; rfl

lemma degree_restriction {v : Finset (Edge n)} (h : DegreeLimit (net false u)) (e : v ⊆ u) :
    DegreeLimit (net false v) := by
  intro x
  apply le_trans _ (h x)
  apply Nat.mul_le_mul_left
  apply card_le_card
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1,e (mem_filter.mp hi).2.2⟩

lemma hits_sum (u : Finset (Edge n)) (U : Finset (Fin n)) :
    ∑ i ∈ U, hits false u i ≤ 2*u.card := by
  have h (i : Fin n) : hits false u i = ∑ e ∈ u, if e ∈ star false i then (1:ℕ) else 0 := by
    rw [sum_boole]
    unfold hits
    congr 1
  simp_rw [h]
  rw [sum_comm]
  calc
    _ ≤ ∑ _e ∈ u, (2:ℕ) := by
      refine sum_le_sum fun e _ => ?_
      rw [sum_boole]
      have sub : U.filter (fun i => e ∈ star false i) ⊆ {e.1,e.2} := by
        intro i hi
        rcases (mem_filter.mp (mem_filter.mp hi).2).2 with a|a <;> simp [← a]
      apply (card_le_card sub).trans
      exact (card_insert_le _ _).trans (by simp)
    _ = _ := by simp [mul_comm]

def pulled (f : Fin n → Fin n) (u : Finset (Edge n)) : Network (Fin n) :=
  fun x y => net false u (f x) (f y)

def forbidden (f : Fin n → Fin n) (u : Finset (Edge n)) :=
  (edges false n \ inside (fixed f)).filter fun e => ¬pulled f u e.1 e.2

lemma forbidden_sub (f : Fin n → Fin n) (u : Finset (Edge n)) :
    forbidden f u ⊆ edges false n \ inside (fixed f) := filter_subset _ _

lemma forbidden_key {x y : Fin n} (hx : x ∈ moved f) (ne : x ≠ y)
    (e : ¬ pulled f u x y) : key false x y ∈ forbidden f u := by
  have h : x ∉ fixed f := fun h => mem_moved.mp hx (mem_fixed.mp h)
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨key_mem false ne,
    fun g => h ((key_inside ne).mp g).1⟩,?_⟩
  rcases le_total x y with l|l
  · simpa [key,l] using e
  · simp only [key,Bool.false_eq_true,ite_false,min_eq_right l,max_eq_left l]
    exact fun a => e (net_symm _ _ a)

lemma forbidden_hits {x : Fin n} (hx : x ∈ moved f) (U : Finset (Fin n)) :
    (nonNbr (pulled f u) U x).card ≤ 1 + hits false (forbidden f u) x := by
  let W := nonNbr (pulled f u) U x
  have sub : (W.erase x).image (key false x) ⊆ forbidden f u ∩ star false x := by
    intro e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    obtain ⟨ne,h⟩ := mem_erase.mp hy
    exact mem_inter.mpr ⟨forbidden_key hx ne.symm (mem_filter.mp h).2,key_star ne.symm⟩
  have h := card_le_card sub
  rw [card_image_of_injective _ (key_inj x)] at h
  change W.card ≤ 1 + (forbidden f u ∩ star false x).card
  by_cases e : x ∈ W
  · rw [card_erase_of_mem e] at h
    omega
  · rw [erase_eq_of_notMem e] at h
    omega

lemma forbidden_total (f : Fin n → Fin n) (u : Finset (Edge n)) (U : Finset (Fin n)) :
    ∑ x ∈ moved f, (nonNbr (pulled f u) U x).card ≤
    (moved f).card + 2*(forbidden f u).card := by
  apply (sum_le_sum (fun x hx => forbidden_hits (u := u) hx U)).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  exact Nat.add_le_add_left (hits_sum _ _) _
end RT
