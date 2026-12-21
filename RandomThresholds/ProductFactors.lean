module

public import RandomThresholds.SmoothCorrection

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma proxy_unit (n : ℕ) {D δ : ℝ} (h : 0 ≤ D) (hd : 0 ≤ δ) :
    proxy n D δ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩

lemma RateOrder.half_high (o : RateOrder n) (h : 1/2 ≤ p) : 6*L n ≤ n*p := by
  linarith only [mul_le_mul_of_nonneg_left h o.hn.le,o.big,o.bulk,o.pos]

lemma RateOrder.proxy_late (o : RateOrder n) {D δ : ℝ} (h : 6*L n ≤ D) (hd : δ ≤ 1) :
    1-proxy n D δ ≤ symRate n := by
  have a := o.late_transition h hd
  rw [transition,ite_eq_right (by linarith [o.pos])] at a
  exact a.trans o.inv

lemma RateOrder.A_late (o : RateOrder n) {D : ℝ} (h : 3*L n ≤ D) :
    1-A (D-L n) ≤ symRate n :=
  A_above_error.trans (exp_le_exp.mpr (by linarith only [h,o.pos]))

lemma RateOrder.proxy_one_diff (o : RateOrder n) {D : ℝ} (h : 0 ≤ D) :
    |proxy n D 1 - transition n D 1| ≤ symRate n := by
  have a : transition n D 1 ≤ proxy n D 1 := by
    rw [transition];split
    · exact (exp_pos _).le
    · exact le_rfl
  rw [abs_of_nonneg (sub_nonneg.mpr a)]
  exact o.drop_transition h

lemma RateOrder.proxy_zero_weighted (o : RateOrder n) (p : ℝ) (h : 0 ≤ p) :
    |A (n*p-L n) * proxy n (n*p) 0 - A (n*p-L n)*transition n (n*p) 0| ≤ 3*symRate n := by
  have a := A_unit (n*p-L n)
  have e := proxy_unit n (mul_nonneg o.hn.le h) (δ:=0) le_rfl
  rw [transition]
  split
  · rename_i v
    have w := A_below_rate (n:=n) (p:=p) (d:=false) (by rw [trial_G]; exact v.le)
    rw [trial_G] at w
    rw [mul_zero,sub_zero,abs_of_nonneg (mul_nonneg a.1 e.1)]
    exact (mul_le_of_le_one_right a.1 e.2).trans w
  · rw [sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (symRate_pos n).le

lemma RateOrder.full_small (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : p ≤ 1/2) :
    p^(n.choose 2) ≤ symRate n := by
  have e := o.empty_tiny (Set.Ioo_subset_Icc_self (flip_open hp))
    (by linarith only [o.half_high (p:=1-p) (by linarith),o.pos])
  rw [sub_sub_cancel] at e
  exact e.trans o.inv

lemma product_close_right {a b v : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (h : 1-b ≤ v) : |a-a*b| ≤ v := by
  obtain ⟨x,y⟩ := product_gap ha hb
  rw [abs_of_nonneg x]
  exact y.trans h

lemma RateOrder.asym_product (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) (d : Bool) :
    |law d n p Asym - A (trialMean d n p-L n)*A (trialMean d n (1-p)-L n)| ≤
      41*symRate n := by
  have g := asym_uniform_error d o.size o.large hp
  rcases le_total p (1-p) with a|a
  · rw [min_eq_left a] at g
    have u := o.A_late (D:=trialMean d n (1-p)) (by
      linarith only [trial_lower d n (flip_open hp).1.le,o.half_order (p:=1-p) (by linarith)])
    apply (abs_sub_le _ (A (trialMean d n p-L n)) _).trans
    exact (add_le_add g (product_close_right (A_unit _) (A_unit _) u)).trans (le_of_eq (by ring))
  · rw [min_eq_right a] at g
    have u := o.A_late (D:=trialMean d n p) (by
      linarith only [trial_lower d n hp.1.le,o.half_order (p:=p) (by linarith)])
    rw [mul_comm (A _) (A _)]
    apply (abs_sub_le _ (A (trialMean d n (1-p)-L n)) _).trans
    exact (add_le_add g (product_close_right (A_unit _) (A_unit _) u)).trans (le_of_eq (by ring))

end RT
