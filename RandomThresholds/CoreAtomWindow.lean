module

public import RandomThresholds.CoreAtomScale

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {r : ℕ → ℝ} {a : ℝ}

lemma universal_atom_approx (hp : Valid r) (k : ℕ) :
    Approx (fun n => L n^k*coreIsoLaw n (r n) (· = k))
      (fun n => L n^k*coreIsoTarget n (r n) (· = k)) :=
  scaled_approx (C:=91) (f:=fun n => coreIsoLaw n (r n) (· = k))
    (g:=fun n => coreIsoTarget n (r n) (· = k))
    (power_order_eventual.mono fun n o => o.coreIso (hp n) (· = k)) k

lemma aut_atom_approx (hp : Valid r) {k : ℕ} (hk : 2 ≤ k) :
    Approx (fun n => L n^k*coreAutLaw false n (r n) (· = k.factorial))
      (fun n => L n^k*coreIsoTarget n (r n) (· = k)) := by
  apply scaled_approx (C:=179)
  filter_upwards [power_order_eventual] with n o
  have a := o.coreAut (hp n) (· = k.factorial)
  simp only [factorial_eq_iff_high hk] at a
  exact a

theorem universals_core_window (hp : Valid r) (k : ℕ)
    (h : Tendsto (fun n => t r n-K n) atTop (𝓝 a)) :
    Tendsto (fun n => L n^k*coreIsoLaw n (r n) (· = k)) atTop
      (𝓝 (poissonMass (exp (-a)) k)) :=
  (universal_atom_approx hp k).limit.mpr (core_atom_limit k h)

theorem aut_core_window (hp : Valid r) {k : ℕ} (hk : 2 ≤ k)
    (h : Tendsto (fun n => t r n-K n) atTop (𝓝 a)) :
    Tendsto (fun n => L n^k*coreAutLaw false n (r n) (· = k.factorial)) atTop
      (𝓝 (poissonMass (exp (-a)) k)) :=
  (aut_atom_approx hp hk).limit.mpr (core_atom_limit k h)

theorem aut_given_core_window (hp : Valid r) {k : ℕ} (hk : 2 ≤ k)
    (h : Tendsto (fun n => t r n-K n) atTop (𝓝 a)) :
    Tendsto (fun n => L n^k*(coreAutLaw false n (r n) (· = k.factorial) /
      law false n (r n) Core)) atTop (𝓝 (exp (-a)^k/k.factorial)) := by
  have g := (aut_core_window hp hk h).div (graph_dense_window hp h).1 (curveF.pos a).ne'
  rw [poissonMass,show exp (-exp (-a)) = F a from rfl,mul_div_cancel_left₀ _ (curveF.pos a).ne'] at g
  exact g.congr' (Eventually.of_forall fun _ => mul_div_assoc _ _ _)

end RT
