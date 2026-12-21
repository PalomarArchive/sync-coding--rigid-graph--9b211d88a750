module

public import RandomThresholds.DegreePower

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateRange.joint_error (h : RateRange d n p) (o : RateOrder n)
    (hd : 99/100*L n ≤ trialMean d n p) :
    |prob (edges d n) p (jointDegree d) -
      (1+meanIso d n p)*prob (edges d n) p (twoPlus d)| ≤
        meanIso d n p*symRate n^4 := by
  let v := prob (edges d n) p (twoPlus d)
  let r := fun i : Fin n => prob (edges d n) p (deletedGood d i)
  have a : 0 ≤ isoProb d n p := pow_nonneg (sub_nonneg.mpr h.valid.2.le) _
  have g : |∑ i : Fin n, isoProb d n p*(r i-v)| ≤
      ∑ _ : Fin n, isoProb d n p*symRate n^4 := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg a]
    exact mul_le_mul_of_nonneg_left (h.delete_rate o hd i) a
  simp only [mul_sub,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at g
  rw [joint_degree_identity,meanIso]
  change |v+(∑ i, isoProb d n p*r i) - _| ≤ _
  rw [show ∀ x y z : ℝ, x+y-(1+z)*x = y-z*x by intros;ring, mul_assoc (n:ℝ) (isoProb d n p),
    mul_assoc (n:ℝ) (isoProb d n p)]
  exact g

lemma joint_factor (n : ℕ) (D : ℝ) :
    A (D-L n)*proxy n D 0 = (1+exp (-(D-L n)))*proxy n D 1 := by
  rw [A,F,proxy,proxy,mul_assoc,← exp_add]
  congr 2
  ring

/-- Joint approximation for no leaves and at most one isolate. -/
theorem RateRange.joint_power (h : RateRange d n p) (o : RateOrder n)
    (hd : 99/100*L n ≤ trialMean d n p) :
    |prob (edges d n) p (jointDegree d) -
      A (trialMean d n p-L n)*transition n (trialMean d n p) 0| ≤ 26*symRate n := by
  have s := symRate_pos n
  have a := symRate_small o.large
  have m := h.mean_iso_power o hd
  have t : 0 ≤ trialMean d n p := by linarith only [hd,o.pos]
  have u : proxy n (trialMean d n p) 1 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
  have v := abs_le.mp (h.joint_error o hd)
  have b := (h.power_pair o hd).1
  have r : 0 ≤ 1+meanIso d n p := by linarith [m.2.1]
  have j := abs_le.mp b
  have k := abs_le.mp m.1
  have l := mul_le_mul_of_nonneg_left a s.le
  have z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.le a 2) s.le
  rw [transition,ite_eq_right (not_lt.mpr hd),joint_factor,abs_le]
  unfold isoTarget at k
  constructor <;> linarith only [v.1,v.2,mul_le_mul_of_nonneg_left j.1 r,
    mul_le_mul_of_nonneg_left j.2 r,mul_le_mul_of_nonneg_right k.1 u.1,
    mul_le_mul_of_nonneg_right k.2 u.1,mul_le_mul_of_nonneg_left u.2 (sq_nonneg (symRate n)),
    mul_le_mul_of_nonneg_right m.2.2 (pow_nonneg s.le 3),
    mul_le_mul_of_nonneg_right m.2.2 s.le,l,z,s]

end RT
