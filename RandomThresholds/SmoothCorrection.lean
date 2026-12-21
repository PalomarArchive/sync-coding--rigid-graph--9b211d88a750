module

public import RandomThresholds.SmoothEmpty

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateOrder.endpoint_small (o : RateOrder n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : n*(n*(1-p))*symRate n ≤ 1) :
    |proxy n (n*(1-p)) 0 - (p^(n.choose 2))^2| ≤ 3*symRate n := by
  have r := symRate_pos n
  have l := symRate_small o.large
  have a := o.hn
  have b := sub_nonneg.mpr hp.2
  have s : 1/(n:ℝ) ≤ symRate n^3 := by
    rw [← exp_log_inv (by have := o.order2;omega),symRate,← exp_nat_mul,exp_le_exp]
    norm_num
    linarith only [o.pos]
  rw [div_le_iff₀ a] at s
  have f : (n:ℝ)*(1-p) ≤ symRate n^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos a r)
    linarith only [s,h]
  have g : (n:ℝ)*(n*(1-p))*(n*(1-p)) ≤ symRate n := by
    linarith only [mul_le_mul_of_nonneg_left f (show 0 ≤ (n:ℝ)*(n*(1-p)) by positivity),
      mul_le_mul_of_nonneg_right h r.le]
  have y : (n:ℝ)*(1-p) ≤ symRate n := f.trans (by nlinarith)
  have t := proxy_zero_shift n (by have := o.order2;omega) (mul_nonneg a.le b)
  have e := empty_power_diff n hp
  rw [abs_sub_comm] at e
  apply (abs_sub_le _ _ _).trans
  apply (add_le_add t e).trans
  nlinarith [pow_le_pow_left₀ (mul_nonneg a.le b) y 2]

lemma RateOrder.endpoint_other (o : RateOrder n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : 1 ≤ n*(n*(1-p))*symRate n) :
    (p^(n.choose 2))^2 ≤ 2*symRate n := by
  have s := symRate_pos n
  have g : (2:ℝ) ≤ n := by exact_mod_cast o.order2
  have e : 1 ≤ 2*((1-p)*(↑(n.choose 2*2):ℝ))*symRate n := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_choose_two]
    linarith only [h,mul_le_mul_of_nonneg_right g (show 0 ≤ n*(1-p)*symRate n from
      mul_nonneg (mul_nonneg o.hn.le (sub_nonneg.mpr hp.2)) s.le)]
  have a : 0 < (1-p)*(↑(n.choose 2*2):ℝ) := by
    by_contra! u
    linarith only [e,mul_nonpos_of_nonpos_of_nonneg u s.le]
  have b : 1-p ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩
  have u := pow_absent b (n.choose 2*2)
  rw [sub_sub_cancel,neg_mul] at u
  rw [← pow_mul]
  apply (u.trans (exp_neg_bound a)).trans
  rw [div_le_iff₀ a]
  linarith only [e]

lemma RateOrder.proxy_early (o : RateOrder n) {D : ℝ}
    (h : D ≤ 99/100*L n) (v : 1 ≤ n*D*symRate n) : proxy n D 0 ≤ 3*symRate n := by
  have s := symRate_pos n
  have t := exp_pos (-(D-L n))
  have y : 1 ≤ 3*(D*exp (-(D-L n)))*symRate n := by
    rcases le_total D 1 with a|a
    · have g : exp D ≤ 3 := (exp_le_exp.mpr a).trans (by linarith [exp_one_certificate.2])
      have e : (n:ℝ) ≤ 3 * exp (-(D-L n)) := by
        have u := mul_le_mul_of_nonneg_right g t.le
        rwa [← exp_add,show D + -(D-L n) = L n by ring,exp_L (by have := o.order2;omega)] at u
      have z : 0 ≤ D := by
        by_contra! j
        linarith only [v,mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg o.hn j) s]
      linarith only [v,mul_le_mul_of_nonneg_right e (mul_nonneg z s.le)]
    · linarith only [o.early_intensity h,mul_le_mul_of_nonneg_right a (mul_pos t s).le]
  have a : 0 < D*exp (-(D-L n)) := by
    by_contra! b
    linarith only [y,mul_nonpos_of_nonpos_of_nonneg b s.le]
  rw [proxy,add_zero]
  apply (exp_neg_bound a).trans
  rw [div_le_iff₀ a]
  linarith only [y]

theorem RateOrder.remove_cut (o : RateOrder n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |proxy n (n*(1-p)) 0 - (p^(n.choose 2))^2 - transition n (n*(1-p)) 0| ≤ 3*symRate n := by
  have s := symRate_pos n
  rw [transition]
  split
  · rename_i h
    rw [sub_zero]
    rcases le_total (n*(n*(1-p))*symRate n) 1 with v|v
    · exact o.endpoint_small hp v
    · have a : 0 ≤ proxy n (n*(1-p)) 0 := (exp_pos _).le
      rw [abs_le]
      constructor <;> linarith only [o.endpoint_other hp v,o.proxy_early h.le v,a,s,
        sq_nonneg (p^(n.choose 2))]
  · rename_i h
    have b : 1-p ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩
    have e := o.empty_tiny b (le_of_not_gt h)
    rw [sub_sub_cancel] at e
    have t : p^(n.choose 2) ≤ 1 := pow_le_one₀ hp.1 hp.2
    have g := mul_le_of_le_one_right (pow_nonneg hp.1 (n.choose 2)) t
    rw [abs_le]
    constructor <;> linarith only [e,g,o.inv,s,sq_nonneg (p^(n.choose 2))]

end RT
