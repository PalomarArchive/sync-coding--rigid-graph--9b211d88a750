module

public import RandomThresholds.MarkedSparse

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

def coreAutLaw (d : Bool) (n : ℕ) (p : ℝ) (P : ℕ → Prop) :=
  law d n p (fun R => Core R ∧ P (autCount R))

theorem PowerOrder.coreAut (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (P : ℕ → Prop) :
    |coreAutLaw false n p P - coreIsoTarget n p (fun k => P k.factorial)| ≤ 179*powerCost n := by
  have g := law_fault_le (n:=n) false (Set.Ioo_subset_Icc_self hp)
    (fun R => Core R ∧ P (autCount R))
    (fun R => Core R ∧ P (NumIsolates (Comp R)).factorial)
    (fun R => Core R ∧ autSet R ≠ isoPerm (Comp R)) (by
      intro R _ h
      by_cases c : Core R
      · have e : autSet R = isoPerm (Comp R) := by_contra fun k => h ⟨c,k⟩
        rw [autCount,e,isoPerm_card]
      · simp [c])
  have b := g.trans (o.graph_core_aut hp)
  have a := o.coreIso hp (fun k => P k.factorial)
  exact ((abs_sub_le _ _ _).trans (add_le_add b a)).trans (le_of_eq (by ring))

theorem uniform_core_marks {c ε : ℝ} (hc : c < 1/100) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1, ∀ P : ℕ → Prop,
      |coreIsoLaw n p P - coreIsoTarget n p P| < ε/(n:ℝ)^c ∧
      |coreAutLaw false n p P - coreIsoTarget n p (fun k => P k.factorial)| < ε/(n:ℝ)^c := by
  filter_upwards [power_order_eventual,powerCost_eventually hc he 179] with n o e
  exact fun _ hp P => ⟨(o.coreIso hp P).trans_lt (by linarith only [e,power_pos n]),
    (o.coreAut hp P).trans_lt e⟩

theorem core_universals_atom (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) (k : ℕ) :
    |coreIsoLaw n p (· = k) -
      (transition n (n*min p (1-p)) (graphShift p) * poissonMass (isoTarget false n (1-p)) k +
        p^(n.choose 2)*ind (n=k))| ≤ 91*powerCost n := by
  have a := o.coreIso hp (· = k)
  rwa [coreIsoTarget,poissonEvent_single] at a

lemma factorial_eq_iff_high {k m : ℕ} (hk : 2 ≤ k) : m.factorial = k.factorial ↔ m = k := by
  constructor
  · intro e
    by_cases a : m = k
    · exact a
    rcases lt_or_gt_of_ne a with b|b
    · have g := Nat.factorial_le (show m ≤ k-1 by omega)
      have h : k.factorial = k*(k-1).factorial := by
        conv => lhs;rw [show k=k-1+1 by omega,Nat.factorial_succ]
        rw [show k-1+1=k by omega]
      have v := Nat.mul_le_mul_right (k-1).factorial hk
      have p := Nat.factorial_pos (k-1)
      omega
    · have g := Nat.factorial_le (show k+1 ≤ m by omega)
      rw [Nat.factorial_succ] at g
      have v := Nat.mul_le_mul_right k.factorial (by omega : 2 ≤ k+1)
      have p := Nat.factorial_pos k
      omega
  · intro e;rw [e]

theorem core_aut_atom (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    {k : ℕ} (hk : 2 ≤ k) :
    |coreAutLaw false n p (· = k.factorial) -
      (transition n (n*min p (1-p)) (graphShift p) * poissonMass (isoTarget false n (1-p)) k +
        p^(n.choose 2)*ind (n=k))| ≤ 179*powerCost n := by
  have a := o.coreAut hp (· = k.factorial)
  simp only [factorial_eq_iff_high hk,coreIsoTarget,poissonEvent_single] at a
  exact a

end RT
