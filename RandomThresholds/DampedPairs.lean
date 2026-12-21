module

public import RandomThresholds.GuardedMaps

@[expose] public section
noncomputable section
namespace RT
open Real Finset
open scoped Classical

variable {n : ℕ} {p : ℝ} {i j : Edge n} {u M : Finset (Edge n)}

def attenuation (n : ℕ) (p : ℝ) := 2 * exp (-(n*(1-p)/2))

lemma pair_exits (e : pairHit i u) :
    exits i.1 {i.1,i.2} ⊆ u ∨ exits i.2 {i.1,i.2} ⊆ u := by
  rcases e with e|e
  · right
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hz
    exact (e.2.2.2 z hz.2.2 hz.2.1).1.2
  · left
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hz
    exact (e.2.2.2 z hz.2.1 hz.2.2).1.2

lemma pair_absences (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (i : Edge n) (hm : M ⊆ edges true n) :
    prob (edges true n) p (fun u => pairHit i u ∧ Disjoint u M) ≤
      attenuation n p*(1-p)^M.card := by
  have c : ({i.1,i.2} : Finset (Fin n)).card ≤ 4 := by
    have a := card_insert_le i.1 ({i.2} : Finset (Fin n))
    rw [card_singleton] at a
    omega
  have x := exits_bound hn hp c (mem_insert_self _ _) hm
  have y := exits_bound hn hp c (mem_insert_of_mem (mem_singleton_self _)) hm
  apply le_trans _ ((prob_or_le _ hp _ _).trans ((add_le_add x y).trans
    (by unfold attenuation; exact le_of_eq (by ring))))
  apply prob_mono _ _ hp
  intro u _ e
  exact (pair_exits e.1).imp (fun h => ⟨h,e.2⟩) (fun h => ⟨h,e.2⟩)

lemma damped_marginal (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) (hi : i ∈ edges false n) :
    pairProb n p ≤ attenuation n p*(1-p)^2 := by
  have g := pair_absences hn hp i ((arcs_sub (edge_ne hi)).trans (star_sub true _))
  rw [arcs_size (edge_ne hi)] at g
  rw [← pair_probability hi]
  exact le_trans (prob_mono _ _ hp fun _ _ e => ⟨e,bad_hole e⟩) g

lemma damped_joint (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hi : i ∈ edges false n) (hj : j ∈ edges false n) (hne : j ≠ i) :
    prob (edges true n) p (fun u => pairHit i u ∧ changed i j u) ≤
      attenuation n p*((if j ∈ closeKeys {i} then (1-p)^4 else 0) + 8*(1-p)^5) := by
  have hq := sub_nonneg.mpr hp.2
  have a : 0 ≤ attenuation n p := by unfold attenuation; positivity
  have hs : insert j {i} ⊆ edges false n := insert_subset hj (singleton_subset_iff.mpr hi)
  have c : (holes (insert j {i})).card = 4 := by rw [holes_card hs,card_pair hne]
  have hm := holes_sub hs
  by_cases e : j ∈ closeKeys {i}
  · rw [ite_eq_left e,mul_add]
    apply le_add_of_le_of_nonneg _ (by positivity)
    have g := pair_absences hn hp i hm
    rw [c] at g
    exact le_trans (prob_mono _ _ hp fun _ _ h => ⟨h.1,changed_both h⟩) g
  · rw [ite_eq_right e,zero_add]
    have g := not_or.mp (show ¬(j.1 ∈ ends {i} ∨ j.2 ∈ ends {i}) from
      fun h => e (mem_filter.mpr ⟨hj,h⟩))
    have d := bridge_holes j {i} g.1 g.2
    apply le_trans (b := (bridge j {i}).card*(attenuation n p*(1-p)^5))
    · apply cover_bound _ hp (bridge j {i}) _
        (fun k u => pairHit i u ∧ Disjoint u (insert k (holes (insert j {i}))))
      · intro u _ h
        obtain ⟨k,hk,hne⟩ := not_subset.mp (changed_requires h.2)
        exact ⟨k,hk,h.1,disjoint_insert_right.mpr ⟨hne,changed_both h⟩⟩
      · intro k hk
        have v := pair_absences hn hp i (insert_subset
          (touched_sub _ _ (mem_inter.mp hk).1) hm)
        rw [card_insert_of_notMem (disjoint_left.mp d hk),c] at v
        exact v
    · have l := bridge_size g.1 g.2
      rw [card_singleton,mul_one] at l
      apply le_trans (mul_le_mul_of_nonneg_right
        (show ((bridge j {i}).card:ℝ) ≤ 8 by exact_mod_cast l) (by positivity))
      exact le_of_eq (by ring)

theorem damped_budget (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    CouplingBudget n p (attenuation n p) :=
  ⟨by unfold attenuation; positivity,fun _ hi => damped_marginal hn hp hi,
    fun _ hi _ hj ne => damped_joint hn hp hi hj ne⟩
end RT
