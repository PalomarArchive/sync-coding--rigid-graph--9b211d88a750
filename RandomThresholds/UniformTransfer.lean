module

public import RandomThresholds.UniformGraphCore

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma proxy_one_F (n : ℕ) {D : ℝ} (h : 0 ≤ D) :
    proxy n D 1 = F (D-L n-log (D+1)) := by
  rw [proxy,F,show -(D-L n-log (D+1)) = log (D+1) + -(D-L n) by ring,exp_add,
    exp_log (by linarith)]

lemma proxy_one_lip (n : ℕ) {D E : ℝ} (h : 0 ≤ D) (g : D ≤ E) :
    proxy n E 1 - proxy n D 1 ≤ E-D := by
  rw [proxy_one_F n h,proxy_one_F n (h.trans g)]
  have a := log_le_log (show 0 < D+1 by linarith) (add_le_add_left g 1)
  rcases le_total (E-L n-log (E+1)) (D-L n-log (D+1)) with l|l
  · linarith only [curveF.mono l,g]
  · linarith only [F_lipschitz_up l,a]

lemma RateOrder.drop_transition (o : RateOrder n) {D : ℝ} (h : 0 ≤ D) :
    proxy n D 1 - transition n D 1 ≤ symRate n := by
  rw [transition]
  split
  · rename_i a
    have y := o.early_intensity a.le
    have z := exp_pos (-(D-L n))
    rw [proxy,sub_zero]
    apply (exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_left z.le
      (show 1 ≤ D+1 by linarith)))).trans
    apply (exp_neg_bound z).trans
    rw [div_le_iff₀ z,mul_comm]
    exact y
  · rw [sub_self]
    exact (symRate_pos _).le

lemma RateOrder.under_transition (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    transition n (2*n*p) 1 - transition n (n*(2*p-p^2)) 1 ≤ 2*symRate n := by
  have a := hp.1
  have b := hp.2
  have c := o.hn
  have y := mul_nonneg c.le (under_open hp).1.le
  have v : n*(2*p-p^2) ≤ 2*n*p := by linarith only [mul_nonneg c.le (sq_nonneg p)]
  rcases le_total (n*p) (24*L n) with g|g
  · have h : RateRange false n p := ⟨o.size,o.large,hp,g⟩
    have e := h.budget.2.2.trans (sym_rate_four o.large)
    rw [trial_G] at e
    have z : transition n (2*n*p) 1 ≤ proxy n (2*n*p) 1 := by
      rw [transition]; split
      · exact (exp_pos _).le
      · exact le_rfl
    linarith only [proxy_one_lip n y v,o.drop_transition y,z,e]
  · have e := mul_le_mul_of_nonneg_left (show p ≤ 2*p-p^2 by nlinarith) c.le
    have w := o.late_transition (D:=n*(2*p-p^2)) (δ:=1)
      (by linarith only [g,e,o.pos]) le_rfl
    linarith only [w,o.inv,symRate_pos n,(o.transition_unit (2*n*p) zero_le_one).2]

theorem ProfileOrder.sparse_transfer (o : ProfileOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) :
    |law true n p Core - transition n (2*n*p) 1| ≤ 42*secondCost n := by
  have c := Set.Ioo_subset_Icc_self hp
  have v := o.direct_core (under_open hp)
    (by nlinarith [mul_nonneg (show 0 ≤ 1/2-p by linarith) (show 0 ≤ 3/2-p by linarith)])
  have r := o.cost_pos
  rw [abs_le]
  constructor
  · linarith only [(core_transfer n c).1,(abs_le.mp v).1,o.under_transition hp,o.cost_sym]
  rcases le_total (2*n*p) (99/100*L n) with a|a
  · have e := o.core_small_rate (d:=true) hp (by rwa [trial_D])
    linarith only [e,(o.transition_unit (2*n*p) zero_le_one).1,r,o.cost_sym]
  · have e := (o.pair_transition (d:=true) hp (by rwa [trial_D])).1
    rw [trial_D,abs_le] at e
    have g : law true n p Core - prob (edges true n) p (twoPlus true) ≤ 4*symRate n :=
      (prob_cost _ c _ _).trans (o.rare_rate c a)
    linarith only [e.2,g,o.cost_sym,r,cost_sq n]

end RT
