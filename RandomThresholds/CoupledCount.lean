module

public import RandomThresholds.PairCoupling

@[expose] public section
noncomputable section
namespace RT
open Real Finset
open scoped Classical

variable {n : ℕ} {p : ℝ} {i : Edge n} {S : Finset (Edge n)}

def pairCount (S : Finset (Edge n)) (u : Finset (Edge n)) :=
  (S.filter (fun j => pairHit j u)).card

def outsideCount (i : Edge n) (S : Finset (Edge n)) (u : Finset (Edge n)) :=
  (S.filter (fun j => filled j {i} u)).card

lemma outside_reads (i : Edge n) (S : Finset (Edge n)) (P : ℕ → Prop) :
    Reads (edges true n \ touched true (ends {i})) (fun u => P (outsideCount i S u)) := by
  intro u v eq
  have h : outsideCount i S u = outsideCount i S v := by
    unfold outsideCount
    congr 1
    apply filter_congr
    intro j _
    apply fill_reads j {i} u v
    intro e he
    obtain ⟨a,b⟩ := mem_sdiff.mp he
    exact eq e (mem_sdiff.mpr ⟨touched_sub _ _ a,b⟩)
  exact iff_of_eq (congrArg P h)

theorem outside_independent (p : ℝ) (i : Edge n) (S : Finset (Edge n)) (P : ℕ → Prop) :
    prob (edges true n) p (fun u => pairHit i u ∧ P (outsideCount i S u)) =
      prob (edges true n) p (pairHit i) * prob (edges true n) p (fun u => P (outsideCount i S u)) := by
  obtain ⟨a,b⟩ := mem_ends (mem_singleton_self i)
  apply prob_indep p (touched_sub _ _) sdiff_subset _ (pair_reads i _ a b) (outside_reads i S P)
  exact disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 h

lemma outside_diff {u : Finset (Edge n)} (e : pairCount S u ≠ outsideCount i S u) :
    ∃ j ∈ S, changed i j u := by
  by_contra! h
  apply e
  unfold pairCount outsideCount
  congr 1
  exact filter_congr fun j hj => not_not.mp (h j hj)

def interaction (n : ℕ) (q : ℝ) (k : ℕ) := 4*n*q^k + (n:ℝ)^2*(8*q^(k+1))

lemma interaction_scaled {η : ℝ} (he : 0 ≤ η) (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : S ⊆ edges false n)
    (i : Edge n) (k : ℕ) (A : Edge n → Finset (Edge n) → Prop)
    (h : ∀ j ∈ S, prob (edges true n) p (A j) ≤
      η * ((if j ∈ closeKeys {i} then (1-p)^k else 0) + 8*(1-p)^(k+1))) :
    prob (edges true n) p (fun u => ∃ j ∈ S, A j u) ≤ η * interaction n (1-p) k := by
  apply (prob_union_le _ _ hp _ _).trans
  apply (sum_le_sum h).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ he
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have c := close_card ({i} : Finset (Edge n))
  rw [card_singleton,mul_one] at c
  have a : (S.filter (· ∈ closeKeys {i})).card ≤ 4*n := by
    exact (card_le_card (fun _ he => (mem_filter.mp he).2)).trans c
  have hn := sub_nonneg.mpr hp.2
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast a) (by positivity))
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hs)).trans (edge_sq n))
      (by positivity))

lemma interaction_bound (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : S ⊆ edges false n)
    (i : Edge n) (k : ℕ) (A : Edge n → Finset (Edge n) → Prop)
    (h : ∀ j ∈ S, prob (edges true n) p (A j) ≤
      (if j ∈ closeKeys {i} then (1-p)^k else 0) + 8*(1-p)^(k+1)) :
    prob (edges true n) p (fun u => ∃ j ∈ S, A j u) ≤ interaction n (1-p) k := by
  simpa only [one_mul] using interaction_scaled zero_le_one hp hs i k A
    (fun j hj => by rw [one_mul]; exact h j hj)

theorem count_cost (hp : p ∈ Set.Icc (0:ℝ) 1) (hi : i ∈ edges false n)
    (hs : S ⊆ edges false n) (hne : i ∉ S) :
    prob (edges true n) p (fun u => pairCount S u ≠ outsideCount i S u) ≤ interaction n (1-p) 2 ∧
    prob (edges true n) p (fun u => pairHit i u ∧ pairCount S u ≠ outsideCount i S u) ≤
      interaction n (1-p) 4 := by
  have a (j) (hj : j ∈ S) := change_cost hp hi (hs hj) (show j ≠ i from ne_of_mem_of_not_mem hj hne)
  constructor
  · apply le_trans _ (interaction_bound hp hs i 2 (changed i) (fun j hj => (a j hj).1))
    exact prob_mono _ _ hp fun _ _ h => outside_diff h
  · apply le_trans _ (interaction_bound hp hs i 4 (fun j u => pairHit i u ∧ changed i j u)
      (fun j hj => (a j hj).2))
    apply prob_mono _ _ hp
    intro u _ h
    obtain ⟨j,hj,g⟩ := outside_diff h.2
    exact ⟨j,hj,h.1,g⟩
/-- A common factor in the marginal and joint probabilities of changed pairs. -/
structure CouplingBudget (n : ℕ) (p η : ℝ) : Prop where
  positive : 0 ≤ η
  marginal : ∀ i ∈ edges false n, pairProb n p ≤ η*(1-p)^2
  joint : ∀ i ∈ edges false n, ∀ j ∈ edges false n, j ≠ i →
    prob (edges true n) p (fun u => pairHit i u ∧ changed i j u) ≤
      η*((if j ∈ closeKeys {i} then (1-p)^4 else 0) + 8*(1-p)^5)

lemma basic_budget (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) : CouplingBudget n p 1 := by
  refine ⟨zero_le_one,?_,?_⟩
  · intro i hi
    rw [one_mul]
    exact (pair_bounds hp hi).2
  · intro i hi j hj ne
    rw [one_mul]
    exact (change_cost hp hi hj ne).2

lemma count_joint_scaled {η : ℝ} (h : CouplingBudget n p η)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hi : i ∈ edges false n)
    (hs : S ⊆ edges false n) (hne : i ∉ S) :
    prob (edges true n) p (fun u => pairHit i u ∧ pairCount S u ≠ outsideCount i S u) ≤
      η * interaction n (1-p) 4 := by
  apply le_trans _ (interaction_scaled h.positive hp hs i 4 (fun j u => pairHit i u ∧ changed i j u)
    (fun j hj => h.joint i hi j (hs hj) (ne_of_mem_of_not_mem hj hne)))
  apply prob_mono _ _ hp
  intro u _ a
  obtain ⟨j,hj,g⟩ := outside_diff a.2
  exact ⟨j,hj,a.1,g⟩
end RT
