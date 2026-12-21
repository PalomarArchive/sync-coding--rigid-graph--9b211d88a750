module

public import RandomThresholds.SystemCost

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {R : Network (Fin n)} {f : Fin n → Fin n} {u : Finset (Edge n)}
variable {x y z w : Fin n} {i j : Edge n} {S : Finset (Edge n)}

def SpectrumLaw (R : Network (Fin n)) :=
  (∀ S, (∃ f, RetractMap R f ∧ foldKeys f = S) ↔ S ⊆ Zset R) ∧
  (∀ k, (∃ f, Pres R f ∧ n-mapRank f = k) ↔ k ≤ Z R) ∧ endoRank R + Z R = n

lemma RetractionSystem.spectrum (g : RetractionSystem R) (l : Loopless R) : SpectrumLaw R :=
  ⟨fun _ => g.support_iff l,g.rank_spectrum l,g.rank l⟩

theorem dense_spectrum (hn : 1000000000000 ≤ L n) (hp : p ∈ Set.Icc (1/2:ℝ) 1) :
    1-2308/(n:ℝ) ≤ law true n p SpectrumLaw := by
  have h : LargeSize n := hn
  have c : p ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hp.1],hp.2⟩
  have a := h.systems hp
  unfold law at a
  rw [prob_not] at a
  apply le_trans _ (show law true n p RetractionSystem ≤ law true n p SpectrumLaw from
    prob_mono _ _ c (fun _ _ g => g.spectrum net_loop))
  unfold law
  linarith only [a]

theorem rank_defect_tv_finite (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) (P : ℕ → Prop) :
    |law true n p (fun R => P (rankDefect R)) - poissonEvent (mu (n*(1-p))) P| ≤
      systemCost n p + 25400/(n:ℝ) := by
  have e := law_fault_le true hp (fun R => P (rankDefect R)) (fun R => P (Z R))
    (fun R : Network (Fin n) => ¬RetractionSystem R)
    (fun R l h => by rw [(not_not.mp h).defect l])
  exact (abs_sub_le _ _ _).trans (add_le_add (e.trans (system_cost_bound hn hp))
    (bad_pair_tv_uniform hn hp P))

theorem rank_defect_tv (hn : 1000000000000 ≤ L n) (hp : p ∈ Set.Icc (1/2:ℝ) 1)
    (P : ℕ → Prop) :
    |law true n p (fun R => P (rankDefect R)) - poissonEvent (mu (n*(1-p))) P| ≤
      27708/(n:ℝ) := by
  have h : LargeSize n := hn
  have c : p ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hp.1],hp.2⟩
  have e := law_fault_le true c (fun R => P (rankDefect R)) (fun R => P (Z R))
    (fun R : Network (Fin n) => ¬RetractionSystem R)
    (fun R l v => by rw [(not_not.mp v).defect l])
  apply ((abs_sub_le _ _ _).trans (add_le_add (e.trans (h.systems hp))
    (bad_pair_tv_uniform (by have := h.size;omega) c P))).trans
  exact le_of_eq (by ring)

end RT
