module

public import RandomThresholds.WeightedAtom

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {P : ℕ → Prop} {k : ℕ} {D : ℝ}

def FirstFactorial (P : ℕ → Prop) (k : ℕ) :=
  P k.factorial ∧ ∀ i : ℕ, P i.factorial → k ≤ i

lemma FirstFactorial.nontrivial (g : FirstFactorial P k) (hk : 2 ≤ k) : ¬P 1 := by
  intro h
  have := g.2 1 (by simpa using h)
  omega

lemma FirstFactorial.point (hk : 2 ≤ k) : FirstFactorial (· = k.factorial) k :=
  ⟨rfl,fun _ a => ((factorial_eq_iff_high hk).mp a).ge⟩

lemma RateOrder.first_sandwich (o : RateOrder n) (g : FirstFactorial P k) (D : ℝ) :
    let u := exp (-(D-L n))
    let v := L n^k*(transition n D 1 * poissonEvent u (fun j => P j.factorial))
    weightedAtom n k D * exp (-u) ≤ v ∧ v ≤ weightedAtom n k D := by
  dsimp only
  have e := mul_nonneg (pow_nonneg o.pos.le k) (o.transition_unit D zero_le_one).1
  have l := poisson_first_lower (exp_pos (-(D-L n))).le (P:=fun j => P j.factorial) g.1
  have t := poisson_first_upper (exp_pos (-(D-L n))).le (P:=fun j => P j.factorial) g.2
  have z : weightedAtom n k D =
      L n^k*transition n D 1*(exp (-(D-L n))^k/k.factorial) := by
    rw [weightedAtom,← o.t_scale,mul_pow]
    ring
  rw [z,← mul_assoc (L n^k) (transition _ _ _) (poissonEvent _ _)]
  refine ⟨?_,mul_le_mul_of_nonneg_left t e⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left l e)
  unfold poissonMass
  exact le_of_eq (by ring)

lemma RateOrder.damping_loss (o : RateOrder n) (D : ℝ) (k : ℕ) :
    atomProfile k (D-K n)*(1-exp (-exp (-(D-L n)))) ≤ atomConstant k*slowRate n := by
  have a := atomProfile_pos k (D-K n)
  apply (mul_le_mul_of_nonneg_left (show 1-exp (-exp (-(D-L n))) ≤ exp (-(D-L n))
    by linarith only [add_one_le_exp (-exp (-(D-L n)))]) a.le).trans
  apply le_trans _ (mul_le_mul (atomConstant_large k) o.scale (one_div_pos.mpr o.pos).le
    (le_trans (by positivity) (atomConstant_large k)))
  rw [← mul_div_assoc,mul_one,le_div_iff₀ o.pos]
  have t := atomProfile_tail k (D-K n)
  rw [← o.t_scale] at t
  linarith only [t]

end RT
