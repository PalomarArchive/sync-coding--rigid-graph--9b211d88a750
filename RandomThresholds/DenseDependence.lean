module

public import RandomThresholds.FullOrderMass

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

def graphException (n : ℕ) (p : ℝ) (P : ℕ → Prop) :=
  p^(n.choose 2) * (law false n p (fun R => P (autCount R)) - ind (P n.factorial))

def completeVariance (n : ℕ) (p : ℝ) := p^(n.choose 2) * (1-p^(n.choose 2))

lemma PowerOrder.dense_separation (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : 1/2 ≤ p) (P : ℕ → Prop) :
    |orderDeficit false n p P - graphException n p P| ≤ 272*powerCost n := by
  let u := transition n (n*(1-p)) (graphShift p)
  let y := factorialLaw false n (1-p) P
  let r := law false n p (fun R => P (autCount R))
  let z := p^(n.choose 2)
  have m : min p (1-p) = 1-p := min_eq_right (by linarith)
  have a := o.coreAut hp P
  rw [coreIsoTarget,m] at a
  change |coreAutLaw false n p P-(u*y+z*ind (P n.factorial))| ≤ _ at a
  have b := o.graph_transition hp
  rw [m] at b
  have t : |(law false n p Core-(u+z))*r| ≤ 88*powerCost n := by
    have c := law_unit false n (Set.Ioo_subset_Icc_self hp) (fun R => P (autCount R))
    rw [abs_mul,abs_of_nonneg (show 0 ≤ r from c.1)]
    exact (mul_le_of_le_one_right (abs_nonneg _) c.2).trans b
  have w : |u*(r-y)| ≤ 5*symRate n := by
    rcases lt_or_ge (n*(1-p)) (99/100*L n) with g|g
    · simp only [u,transition,ite_eq_left g,zero_mul,abs_zero]
      exact mul_nonneg (by norm_num) (symRate_pos n).le
    have j : u ∈ Set.Icc (0:ℝ) 1 :=
      o.transition_unit _ (by unfold graphShift;split <;> norm_num)
    rw [abs_mul,abs_of_nonneg j.1]
    apply (mul_le_of_le_one_left (abs_nonneg _) j.2).trans
    have e := o.autCount_direct (d:=false) (flip_open hp) (by linarith) (by rwa [trial_G]) P
    rw [← autCount_flip] at e
    exact e
  change |law false n p Core*r-coreAutLaw false n p P-z*(r-ind (P n.factorial))| ≤ _
  rw [abs_le] at a t w ⊢
  constructor <;> linarith only [a.1,a.2,t.1,t.2,w.1,w.2,power_sym n]

end RT
