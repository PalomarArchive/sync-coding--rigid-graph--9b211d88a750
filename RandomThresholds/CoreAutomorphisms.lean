module

public import RandomThresholds.AutoStructure

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma complete_isoPerm {R : Network (Fin n)} (loop : Loopless R) (h : Complete R) :
    autSet R = isoPerm (Comp R) := by
  rw [← autSet_comp loop]
  apply autSet_eq
  rintro ⟨_,_,x,e,_⟩
  exact e (fun _ => ⟨fun g => g.2 (h g.1),fun g => g.2 (h g.1)⟩)

theorem PowerOrder.graph_core_aut (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    law false n p (fun R => Core R ∧ autSet R ≠ isoPerm (Comp R)) ≤ 88*powerCost n := by
  have c := Set.Ioo_subset_Icc_self hp
  rcases le_total p (1/2) with h|h
  · have a := o.rigid_sparse_gap false hp h
    rw [← symmetric_core_exact] at a
    apply le_trans _ (a.trans (by linarith only [power_sym n,power_pos n]))
    apply prob_mono _ _ c
    rintro u _ ⟨g,e⟩
    exact ⟨g,fun t => e ((autSet_comp net_loop).symm.trans
      (asym_isoPerm ((asym_comp net_loop).mpr t)))⟩
  rcases le_total (99/100*L n) (n*(1-p)) with a|a
  · have v := o.moves_rate (d:=false) (flip_open hp) (by linarith) (by rwa [trial_G])
    rw [← law_comp] at v
    apply le_trans _ (v.trans (by linarith only [power_sym n,power_pos n]))
    apply prob_mono _ _ c
    rintro u _ ⟨_,e⟩
    exact by_contra fun g => e ((autSet_comp net_loop).symm.trans (autSet_eq g))
  · have g := o.sparse_leaves_rate (flip_open hp) (by rwa [trial_G])
    have b := comp_leaf_bound n (Set.Ioo_subset_Icc_self (flip_open hp))
    rw [sub_sub_cancel] at b g
    have e : prob (edges false n) p (fun u => Core (net false u) ∧ u ≠ edges false n) ≤
        88*powerCost n := by
      rw [full_mass,edges_G]
      linarith only [b,g,power_sym n]
    apply le_trans _ e
    apply prob_mono _ _ c
    rintro u _ ⟨k,z⟩
    exact ⟨k,fun eq => z (by rw [eq];exact complete_isoPerm net_loop (net_full _))⟩

def UniversalPermutations (R : Network (Fin n)) :=
  ∀ f : Fin n → Fin n, Pres R f ↔ Function.Bijective f ∧
    ∀ x, f x ≠ x → Isolate (Comp R) x

theorem universal_permutations {R : Network (Fin n)} (c : Core R)
    (h : autSet R = isoPerm (Comp R)) : UniversalPermutations R := by
  intro f
  constructor
  · intro g
    have a := core_iff_auto.mp c f g
    let σ := Equiv.ofBijective f a.1
    have b : σ ∈ autSet R := (mem_autSet _).mpr a
    rw [h,mem_isoPerm] at b
    exact ⟨a.1,b⟩
  · rintro ⟨a,b⟩
    let σ := Equiv.ofBijective f a
    have g : σ ∈ isoPerm (Comp R) := (mem_isoPerm _).mpr b
    rw [← h,mem_autSet] at g
    exact fun i j => (g.2 i j).mpr

theorem core_graph_endomorphisms {c ε : ℝ} (hc : c < 1/100) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1,
      1-ε/(n:ℝ)^c < law false n p (fun R => Core R → UniversalPermutations R) := by
  filter_upwards [power_order_eventual,powerCost_eventually hc he 88] with n o e
  intro p hp
  apply lt_of_lt_of_le (sub_lt_sub_left ((o.graph_core_aut hp).trans_lt e) _)
  unfold law
  rw [← prob_not]
  exact prob_mono _ _ (Set.Ioo_subset_Icc_self hp) fun _ _ g a =>
    universal_permutations a (by_contra fun v => g ⟨a,v⟩)

end RT
