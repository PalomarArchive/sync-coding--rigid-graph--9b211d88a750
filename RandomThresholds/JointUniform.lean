module

public import RandomThresholds.JointCountTV

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma poissonJoint_unit {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (P : ℕ → ℕ → Prop) :
    poissonJoint a b P ∈ Set.Icc (0:ℝ) 1 := by
  apply isClosed_Icc.mem_of_tendsto (poissonJoint_limit ha hb P)
  apply Eventually.of_forall
  intro m
  have v (k : ℕ) : 0 ≤ poissonMass a k := by unfold poissonMass;positivity
  constructor
  · exact sum_nonneg fun k _ => mul_nonneg (v k) (poissonEvent_unit hb _).1
  · apply le_trans (b:=∑ k ∈ range m, poissonMass a k)
    · exact sum_le_sum fun k _ => mul_le_of_le_one_right (v k) (poissonEvent_unit hb _).2
    · simpa only [poissonCut,ind,ite_true,one_mul] using
        (poissonCut_bounds m (fun _ => True) ha).2

lemma poissonJoint_origin {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (P : ℕ → ℕ → Prop) :
    |poissonJoint a b P-ind (P 0 0)| ≤ a+b := by
  have u := poissonEvent_lip ha (le_refl (0:ℝ)) (fun k => P k 0)
  rw [poisson_zero_parameter,sub_zero,abs_of_nonneg ha] at u
  have g : |poissonJoint a b P-poissonEvent a (fun k => P k 0)| ≤ b := by
    apply le_of_tendsto (((poissonJoint_limit ha hb P).sub
      (poissonCut_limit ha (fun k => P k 0))).abs)
    apply Eventually.of_forall
    intro m
    rw [poissonCut,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ k ∈ range m, poissonMass a k*b := by
        apply sum_le_sum
        intro k _
        have hk : 0 ≤ poissonMass a k := by unfold poissonMass;positivity
        rw [mul_comm (ind _),← mul_sub,abs_mul,abs_of_nonneg hk]
        have w := poissonEvent_lip hb (le_refl (0:ℝ)) (P k)
        rw [poisson_zero_parameter,sub_zero,abs_of_nonneg hb] at w
        exact mul_le_mul_of_nonneg_left w hk
      _ ≤ b := by
        rw [← sum_mul]
        apply mul_le_of_le_one_left hb
        simpa only [poissonCut,ind,ite_true,one_mul] using
          (poissonCut_bounds m (fun _ => True) ha).2
  exact ((abs_sub_le _ _ _).trans (add_le_add g u)).trans_eq (add_comm _ _)

lemma RateOrder.late_pair (o : RateOrder n) (d : Bool) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : 24*L n ≤ n*p) (P : ℕ → ℕ → Prop) :
    |countPairLaw d n p P-ind (P 0 0)| ≤ 1/(n:ℝ) := by
  have g := event_difference (s:=edges d n) hp (fun u => P (NumIsolates (net d u)) (J d u))
    (fun _ => P 0 0) (fun u => ¬twoPlus d u) (by
      intro u v
      obtain ⟨a,b⟩ := twoPlus_iff.mp (not_not.mp v)
      rw [a,b])
  rw [prob_not] at g
  have a : prob (edges d n) p (fun _ => P 0 0) = ind (P 0 0) := avg_const _ _ _
  rw [a] at g
  exact g.trans (by linarith only [twoPlus_markov d n hp,o.high_degree d hp h])

theorem RateOrder.pair_tv (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hd : 99/100*L n ≤ trialMean d n p) (P : ℕ → ℕ → Prop) :
    |countPairLaw d n p P -
      poissonJoint (isoTarget d n p) (trialMean d n p*isoTarget d n p) P| ≤ 20*symRate n^2 := by
  rcases le_total (n*p) (24*L n) with h|h
  · exact RateRange.pair_tv ⟨o.size,o.large,hp,h⟩ o hd P
  have a := (isoTarget_pos d n p).le
  have b : 0 ≤ trialMean d n p := by linarith only [hd,o.pos]
  have v := poissonJoint_origin a (mul_nonneg b a) P
  rw [abs_sub_comm] at v
  have g : 6*L n ≤ trialMean d n p := by linarith only [trial_lower d n hp.1.le,h,o.pos]
  have t : isoTarget d n p + trialMean d n p*isoTarget d n p ≤ 1/(n:ℝ) := by
    let D := trialMean d n p
    have e := pow_div_factorial_le_exp (D/2) (by unfold D;positivity) 2
    norm_num [Nat.factorial] at e
    have j : D+1 ≤ exp (D/2) := by unfold D at *; nlinarith [o.large]
    have k : exp (D/2)*isoTarget d n p ≤ 1/(n:ℝ) := by
      rw [isoTarget,← exp_add,← exp_log_inv (by have := o.order2;omega),exp_le_exp]
      unfold D
      linarith only [g,o.pos]
    exact le_trans (le_of_eq (by ring : _ = (D+1)*isoTarget d n p))
      ((mul_le_mul_of_nonneg_right j a).trans k)
  have r := pow_le_pow_of_le_one (symRate_pos n).le
    ((symRate_small o.large).trans (by norm_num)) (by decide : 2 ≤ 6)
  apply ((abs_sub_le _ _ _).trans (add_le_add
    (o.late_pair d (Set.Ioo_subset_Icc_self hp) h P) (v.trans t))).trans
  linarith only [r,o.six,sq_nonneg (symRate n)]

end RT
