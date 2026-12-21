module

public import RandomThresholds.MarkedDense

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateOrder.full_no_isolates (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : 1/2 ≤ p) : law false n p (fun R => NumIsolates R ≠ 0) ≤ symRate n := by
  have c := Set.Ioo_subset_Icc_self hp
  have v := o.high_degree false c (by linarith only [o.big,o.bulk,o.pos,mul_le_mul_of_nonneg_left h o.hn.le])
  have a : law false n p (fun R => NumIsolates R ≠ 0) ≤
      prob (edges false n) p (fun u => ¬twoPlus false u) :=
    prob_mono _ _ c fun _ _ e g => e (twoPlus_iff.mp g).2
  rw [prob_not] at a
  linarith only [a,v,twoPlus_markov false n c,o.inv]

lemma PowerOrder.coreIso_sparse (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) (P : ℕ → Prop) :
    |coreIsoLaw n p P - coreIsoTarget n p P| ≤ 43*powerCost n := by
  have c := Set.Ioo_subset_Icc_self hp
  have a := law_fault_le (n:=n) false c (fun R => Core R ∧ P (NumIsolates (Comp R)))
    (fun R => Core R ∧ P 0) (fun R => NumIsolates (Comp R) ≠ 0)
    (fun _ _ k => by rw [not_not.mp k])
  have e : law false n p (fun R => Core R ∧ P 0) = law false n p Core*ind (P 0) := by
    by_cases k : P 0 <;> simp [law,k,prob,ind]
  rw [e,law_comp p false (fun R => NumIsolates R ≠ 0)] at a
  have u := a.trans (o.full_no_isolates (flip_open hp) (by linarith))
  have b := product_dist_unit (a:=law false n p Core) (y:=poissonEvent (isoTarget false n (1-p)) P)
    (ind_unit (P 0)) (o.transition_unit (n*p) zero_le_one)
  have k := poissonEvent_lip (isoTarget_pos false n (1-p)).le (le_refl (0:ℝ)) P
  rw [poisson_zero_parameter,abs_sub_comm,sub_zero,abs_of_pos (isoTarget_pos _ _ _)] at k
  have f : isoTarget false n (1-p) ≤ symRate n := by
    rw [isoTarget,trial_G,symRate,exp_le_exp]
    linarith only [o.half_order (p:=1-p) (by linarith),o.pos]
  have l := b.trans (add_le_add (o.direct_core hp (by linarith)) (k.trans f))
  have r := (abs_sub_le _ _ _).trans (add_le_add u l)
  have j := pow_nonneg hp.1.le (n.choose 2)
  have t := (mul_le_of_le_one_right j (ind_unit (P n)).2).trans (o.full_small hp h)
  change |coreIsoLaw n p P - _| ≤ _ at r
  rw [coreIsoTarget,graphShift,ite_eq_left h,min_eq_left (by linarith : p ≤ 1-p),abs_le]
  rw [abs_le] at r
  constructor <;> linarith only [r.1,r.2,t,mul_nonneg j (ind_unit (P n)).1,power_sym n]

theorem PowerOrder.coreIso (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (P : ℕ → Prop) : |coreIsoLaw n p P - coreIsoTarget n p P| ≤ 91*powerCost n := by
  rcases le_or_gt p (1/2) with h|h
  · exact (o.coreIso_sparse hp h P).trans (by linarith only [power_pos n])
  · have a := o.coreIso_dense (flip_open hp) (by linarith) P
    rwa [sub_sub_cancel] at a

end RT
