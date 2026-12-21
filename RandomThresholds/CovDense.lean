module

public import RandomThresholds.CovSparse

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateOrder.asym_full (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    A (n*(1-p)-L n)*p^(n.choose 2) ≤ 3*symRate n := by
  have a := A_unit (n*(1-p)-L n)
  rcases le_total (n*(1-p)) (99/100*L n) with v|v
  · have w := A_below_rate (d:=false) (p:=1-p) (n:=n) (by rwa [trial_G])
    rw [trial_G] at w
    exact (mul_le_of_le_one_right a.1 (pow_le_one₀ hp.1.le hp.2.le)).trans w
  · have w := o.empty_tiny (Set.Ioo_subset_Icc_self (flip_open hp)) v
    rw [sub_sub_cancel] at w
    exact (mul_le_of_le_one_left (pow_nonneg hp.1.le _) a.2).trans
      (by linarith only [w,o.inv,symRate_pos n])

lemma RateOrder.asym_dense_loss (o : RateOrder n) {s : ℝ} (hs : 0 ≤ s) :
    A (2*s-L n)*(1-Dcore s) ≤ 3*symRate n := by
  have a := A_unit (2*s-L n)
  have u := dc_unit hs
  rcases le_total (2*s) (99/100*L n) with v|v
  · have e : (n:ℝ)*(s/n) = s := mul_div_cancel₀ s o.hn.ne'
    have w := A_below_rate (d:=true) (p:=s/n) (n:=n) (by rwa [trial_D,mul_assoc,e])
    rw [trial_D,mul_assoc,e] at w
    exact (mul_le_of_le_one_right a.1 (by linarith only [u.1])).trans w
  · exact (mul_le_of_le_one_left (sub_nonneg.mpr u.2) a.2).trans
      (by linarith only [o.small_dc v,symRate_pos n])

theorem PowerOrder.cov_dense (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (d : Bool) (h : 1/2 ≤ p) :
    |asymCoreCov d n p| ≤ 231*powerCost n := by
  have hq := flip_open hp
  have g := mul_pos o.hn hq.1
  cases d
  · let a := A (n*(1-p)-L n)
    let u := transition n (n*(1-p)) 0
    have v := o.cov_dist hp false (u+p^(n.choose 2)) (a*u)
    dsimp only at v
    rw [min_eq_right (by linarith : 1-p ≤ p),trial_G] at v
    have e := o.flipped_rigidity hq (by linarith)
    have f := o.complement_core hq (by linarith)
    rw [sub_sub_cancel] at e f
    change |law false n p Rigid-a*u| ≤ _ at e
    change |law false n p Core-(u+p^(n.choose 2))| ≤ _ at f
    have y : a*p^(n.choose 2) ≤ 3*symRate n := o.asym_full hp
    have z := mul_nonneg (show 0 ≤ a from (A_unit _).1) (pow_nonneg hp.1.le (n.choose 2))
    change |asymCoreCov false n p - (a*u-a*(u+p^(n.choose 2)))| ≤ _ at v
    rw [abs_le] at v ⊢
    constructor <;> linarith only [v.1,v.2,e,f,y,z,power_sym n,power_pos n]
  · let a := A (2*(n*(1-p))-L n)
    let u := Dcore (n*(1-p))
    have v := o.cov_dist hp true u a
    dsimp only at v
    rw [min_eq_right (by linarith : 1-p ≤ p),trial_D,mul_assoc 2] at v
    have e : |law true n p Rigid-a| ≤ 43*powerCost n := o.dense_rigid_cost hp h
    have f : |law true n p Core-u| ≤ powerCost n :=
      (o.dense p ⟨h,hp.2.le⟩).trans o.power_order
    have y : a*(1-u) ≤ 3*symRate n := o.asym_dense_loss g.le
    have z := mul_nonneg (show 0 ≤ a from (A_unit _).1)
      (show 0 ≤ 1-u from sub_nonneg.mpr (dc_unit g.le).2)
    change |asymCoreCov true n p - (a-a*u)| ≤ _ at v
    rw [abs_le] at v ⊢
    constructor <;> linarith only [v.1,v.2,e,f,y,z,power_sym n,power_pos n]

theorem PowerOrder.covariance (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (d : Bool) : |asymCoreCov d n p - covApprox n (trialMean d n p) 1| ≤
      232*powerCost n := by
  rcases le_total p (1/2) with h|h
  · exact (o.cov_sparse hp d h).trans (by linarith only [power_pos n])
  · have a := o.A_late (D:=trialMean d n p) (by
      linarith only [trial_lower d n hp.1.le,o.half_order h])
    have b := o.transition_unit (trialMean d n p) zero_le_one
    have g := sub_nonneg.mpr (A_unit (trialMean d n p-L n)).2
    apply (abs_sub _ _).trans
    rw [covApprox,abs_of_nonneg (mul_nonneg b.1 g)]
    exact (add_le_add (o.cov_dense hp d h) ((mul_le_of_le_one_left g b.2).trans a)).trans
      (by linarith only [power_sym n])

end RT
