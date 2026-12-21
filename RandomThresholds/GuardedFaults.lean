module

public import RandomThresholds.GuardBound

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {u : Finset (Edge n)}

def guardedPattern (k : ℕ) (x y : Fin n) (V : Finset (Fin n)) (M u : Finset (Edge n)) :=
  x ∈ V ∧ y ∈ V ∧ x ≠ y ∧ V.card ≤ 4 ∧ M ⊆ edges true n ∧ M ⊆ V ×ˢ V ∧
    M.card = k ∧ Guard (net true u) x y ∧ Disjoint u M

lemma guarded_pattern_bound (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) (k : ℕ)
    (x y : Fin n) (V : Finset (Fin n)) (M : Finset (Edge n)) :
    prob (edges true n) p (guardedPattern k x y V M) ≤ (1-p)^k*guardFactor n (1-p) := by
  by_cases ex : ∃ u, guardedPattern k x y V M u
  · obtain ⟨_,a,b,c,d,e,f,g,_⟩ := ex
    rw [← g]
    apply le_trans _ (guard_bound hn hp a b c d e f)
    exact prob_mono _ _ hp (by rintro u _ ⟨_,_,_,_,_,_,_,h⟩; exact h)
  · push Not at ex
    have hq := sub_nonneg.mpr hp.2
    simp only [prob,ind,ite_eq_right (ex _),avg_const]
    unfold guardFactor
    positivity

def tripleFault (f : Triple n → Finset (Edge n)) (u : Finset (Edge n)) :=
  ∃ t : Triple n, guardedPattern 4 t.1 t.2.1 {t.1,t.2.1,t.2.2} (f t) u

def quadFault (f : Quad n → Finset (Edge n)) (u : Finset (Edge n)) :=
  ∃ t : Quad n, guardedPattern 5 t.1 t.2.1 {t.1,t.2.1,t.2.2.1,t.2.2.2} (f t) u

def crossReverse : Quad n → Finset (Edge n)
  | (a,c,v,w) => {(a,c),(c,a),(v,w),(w,v),(v,c)}

def guardedFaults (u : Finset (Edge n)) :=
  (tripleFault shared u ∨ tripleFault outgoing u) ∨
    (tripleFault incoming u ∨ (quadFault crossArc u ∨ quadFault crossReverse u))

lemma triple_fault_bound (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (f : Triple n → Finset (Edge n)) :
    prob (edges true n) p (tripleFault f) ≤ (n:ℝ)^3*((1-p)^4*guardFactor n (1-p)) := by
  have e := cover_bound (edges true n) hp (univ : Finset (Triple n)) (tripleFault f)
    (fun t => guardedPattern 4 t.1 t.2.1 {t.1,t.2.1,t.2.2} (f t))
    ((1-p)^4*guardFactor n (1-p)) (by rintro u _ ⟨i,h⟩; exact ⟨i,mem_univ _,h⟩)
      (fun _ _ => guarded_pattern_bound hn hp _ _ _ _ _)
  simpa [Triple,pow_succ,mul_assoc] using e

lemma quad_fault_bound (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (f : Quad n → Finset (Edge n)) :
    prob (edges true n) p (quadFault f) ≤ (n:ℝ)^4*((1-p)^5*guardFactor n (1-p)) := by
  have e := cover_bound (edges true n) hp (univ : Finset (Quad n)) (quadFault f)
    (fun t => guardedPattern 5 t.1 t.2.1 {t.1,t.2.1,t.2.2.1,t.2.2.2} (f t))
    ((1-p)^5*guardFactor n (1-p)) (by rintro u _ ⟨i,h⟩; exact ⟨i,mem_univ _,h⟩)
      (fun _ _ => guarded_pattern_bound hn hp _ _ _ _ _)
  simpa [Quad,pow_succ,mul_assoc] using e

theorem guarded_fault_bound (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    prob (edges true n) p guardedFaults ≤
      (3*(n:ℝ)^3*(1-p)^4 + 2*(n:ℝ)^4*(1-p)^5)*guardFactor n (1-p) := by
  have a := triple_fault_bound hn hp
  have b := quad_fault_bound hn hp
  unfold guardedFaults
  apply (prob_or_le _ hp _ _).trans
  apply le_trans (add_le_add ((prob_or_le _ hp _ _).trans (add_le_add (a shared) (a outgoing)))
    ((prob_or_le _ hp _ _).trans (add_le_add (a incoming)
      ((prob_or_le _ hp _ _).trans (add_le_add (b crossArc) (b crossReverse))))))
  exact le_of_eq (by ring)
end RT
