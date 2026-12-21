module

public import RandomThresholds.JointUniform

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {a b : ℝ}

lemma poisson_no_leaves (a b : ℝ) (P : ℕ → Prop) :
    poissonJoint a b (fun k j => j = 0 ∧ P k) = exp (-b)*poissonEvent a P := by
  rw [poissonJoint,poissonEvent,← tsum_mul_left]
  apply tsum_congr
  intro k
  by_cases e : P k
  · simp only [e,and_true,poissonEvent_zero,ind,ite_true,one_mul]
    ring
  · simp [e,poissonEvent,ind]

def coreIsoLaw (n : ℕ) (p : ℝ) (P : ℕ → Prop) :=
  law false n p (fun R => Core R ∧ P (NumIsolates (Comp R)))

def coreIsoTarget (n : ℕ) (p : ℝ) (P : ℕ → Prop) :=
  transition n (n*min p (1-p)) (graphShift p) * poissonEvent (isoTarget false n (1-p)) P +
    p^(n.choose 2)*ind (P n)

lemma coreIso_flip (n : ℕ) (p : ℝ) (P : ℕ → Prop) :
    coreIsoLaw n (1-p) P =
      law false n p (fun R => Core (Comp R) ∧ P (NumIsolates R)) := by
  rw [coreIsoLaw,← law_comp]
  apply prob_congr
  intro u _
  dsimp only
  rw [comp_invol net_loop]

lemma RateOrder.no_leaves_tv (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hd : 99/100*L n ≤ n*p) (P : ℕ → Prop) :
    |prob (edges false n) p (fun u => J false u = 0 ∧ P (NumIsolates (net false u))) -
      transition n (n*p) 0*poissonEvent (isoTarget false n p) P| ≤ symRate n := by
  have v := o.pair_tv (d:=false) hp (by rwa [trial_G]) (fun k j => j = 0 ∧ P k)
  rw [countPairLaw,poisson_no_leaves,trial_G] at v
  rw [transition,ite_eq_right (not_lt.mpr hd),proxy,add_zero]
  unfold isoTarget at v ⊢
  rw [trial_G] at v ⊢
  exact v.trans (by nlinarith [symRate_pos n,symRate_small o.large])

lemma ind_unit (P : Prop) : ind P ∈ Set.Icc (0:ℝ) 1 := by unfold ind;split <;> norm_num

end RT
