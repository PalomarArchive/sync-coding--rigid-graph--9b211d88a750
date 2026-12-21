module

public import RandomThresholds.SparseCut

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n h : ℕ} {u : Finset (Edge n)} {p : ℝ}

def ThinImage (p : ℝ) (h : ℕ) (u : Finset (Edge n)) :=
  ∀ W : Finset (Fin n), W.Nonempty → W.card*p < 32 →
    (u ∩ inside W).card < h*W.card

def ColoredOn (u : Finset (Edge n)) (S : Finset (Fin n)) (c : Fin n → Fin (2*h)) :=
  ∀ x ∈ S, ∀ y ∈ S, net false u x y → c x ≠ c y

def BigIndependent (h : ℕ) (u : Finset (Edge n)) :=
  ∃ W : Finset (Fin n), n ≤ 2*h*W.card ∧ Disjoint u (inside W)

lemma image_low_vertex (a : ThinImage p h u) (W : Finset (Fin n))
    (hw : W.Nonempty) (hs : W.card*p < 32) :
    ∃ x ∈ W, (nbrs (net false u) x ∩ W).card < 2*h := by
  by_contra! b
  have g : W.card*(2*h) ≤ 2*(u ∩ inside W).card := by
    apply le_trans _ (hits_sum _ W)
    calc
      _ = ∑ _i ∈ W, 2*h := by simp
      _ ≤ _ := sum_le_sum fun i hi => by rw [← hits_inside hi]; exact b i hi
  linarith only [a W hw hs,g]

lemma image_coloring (a : ThinImage p h u) (hp : 0 ≤ p) (hh : 0 < h)
    (W : Finset (Fin n)) (hs : W.card*p < 32) :
    ∃ c : Fin n → Fin (2*h), ColoredOn u W c := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with rfl|hw
    · exact ⟨fun _ => ⟨0,by omega⟩,by simp [ColoredOn]⟩
    obtain ⟨x,hx,small⟩ := image_low_vertex a W hw hs
    have he : ((W.erase x).card:ℝ)*p < 32 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) hp) hs
    obtain ⟨c,hc⟩ := ih (W.erase x) (erase_ssubset hx) he
    let S := nbrs (net false u) x ∩ W
    have miss : ∃ j : Fin (2*h), j ∉ S.image c := by
      by_contra! e
      have g := card_le_card (show univ ⊆ S.image c from fun i _ => e i)
      rw [card_univ,Fintype.card_fin] at g
      exact not_le_of_gt small (g.trans card_image_le)
    obtain ⟨j,hj⟩ := miss
    have neq (y) (hy : y ∈ W) (e : net false u x y) : j ≠ c y := by
      intro g
      exact hj (mem_image.mpr ⟨y,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,hy⟩,g.symm⟩)
    refine ⟨fun y => if y = x then j else c y,?_⟩
    intro i hi k hk e
    by_cases l : i = x
    · subst i
      simpa [e.1.symm] using neq k hk e
    by_cases r : k = x
    · subst k
      simpa [l] using (neq i hi (net_symm _ _ e)).symm
    simpa [l,r] using hc i (mem_erase.mpr ⟨l,hi⟩) k (mem_erase.mpr ⟨r,hk⟩) e

lemma color_class (c : Fin n → Fin (2*h)) (hh : 0 < h) :
    ∃ j, n ≤ 2*h*(univ.filter (fun x => c x = j)).card := by
  let F := fun j => univ.filter fun x => c x = j
  have nonempty : (univ : Finset (Fin (2*h))).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨j,_,hj⟩ := exists_max_image _ (fun i => (F i).card) nonempty
  have sub : (univ : Finset (Fin n)) ⊆ univ.biUnion F :=
    fun x _ => mem_biUnion.mpr ⟨c x,mem_univ _,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have g := ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum hj)
  exact ⟨j,by simpa only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] using g⟩

theorem small_image_independent {f : Fin n → Fin n}
    (a : ThinImage p h u) (hp : 0 ≤ p) (hh : 0 < h)
    (hf : Proper (net false u) f) (hs : (fixed f).card*p < 32) : BigIndependent h u := by
  obtain ⟨c,hc⟩ := image_coloring a hp hh (fixed f) hs
  obtain ⟨j,hj⟩ := color_class (c ∘ f) hh
  refine ⟨_,hj,disjoint_left.mpr ?_⟩
  intro e he hv
  obtain ⟨a,l,r⟩ := mem_inside.mp hv
  have h : net false u e.1 e.2 := ⟨edge_ne a,by rwa [edge_key a]⟩
  exact hc _ (mem_fixed.mpr (hf.2.1 _)) _ (mem_fixed.mpr (hf.2.1 _)) (hf.1 h)
    ((mem_filter.mp l).2.trans (mem_filter.mp r).2.symm)
end RT
