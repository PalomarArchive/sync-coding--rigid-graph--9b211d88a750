module

public import RandomThresholds.UniformOverlap

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateOrder.order_cost (o : RateOrder n) : 27131/(n:ℝ) ≤ secondCost n := by
  apply le_trans _ (cost_sq n)
  rw [div_le_div_iff₀ o.hn (pow_pos o.pos _),one_mul]
  have v := (mul_le_mul_of_nonneg_left o.inv (pow_nonneg o.pos.le 3)).trans
    (o.pow (by decide : 3 ≤ 8))
  rw [← mul_div_assoc,mul_one,div_le_iff₀ o.hn,one_mul] at v
  linarith only [v,mul_le_mul_of_nonneg_right o.large (sq_nonneg (L n)),sq_nonneg (L n)]

lemma RateOrder.small_dc (o : RateOrder n) {s : ℝ} (h : 99/100*L n ≤ 2*s) :
    1-Dcore s ≤ 2*symRate n := by
  have b : exp (-s) ≤ symRate n := exp_le_exp.mpr (by linarith only [h,o.pos])
  linarith only [dc_tail_exp (show 0 ≤ s by linarith [o.pos]),b]

lemma ProfileOrder.dense_rigid_cost (o : ProfileOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : 1/2 ≤ p) : |law true n p Rigid - A (2*(n*(1-p))-L n)| ≤ 43*secondCost n := by
  have a := asym_uniform_error true o.size o.large hp
  rw [min_eq_right (by linarith : 1-p ≤ p)] at a
  simp only [b,↓reduceIte,Nat.cast_ofNat,mul_assoc,abs_le] at a
  have g := law_bounds true n (Set.Ioo_subset_Icc_self hp)
  have s := o.cost_pos
  rw [abs_le]
  refine ⟨?_,by linarith only [g.fst,a.2,o.cost_sym,s]⟩
  rcases le_total (2*(n*(1-p))) (99/100*L n) with v|v
  · have e := A_below_rate (d:=true) (p:=1-p) (n:=n) (by rwa [trial_D,mul_assoc])
    rw [trial_D,mul_assoc] at e
    linarith only [e,o.cost_sym,s,g.nn]
  · have e := (abs_le.mp ((o.dense p ⟨h,hp.2.le⟩).trans o.order_cost)).1
    linarith only [o.small_dc v,g.low,a.1,o.cost_sym,e]

lemma RateOrder.dense_factors (o : RateOrder n) (h : p ≤ 1/2) :
    1-Dcore (n*(1-p)) ≤ 2*symRate n ∧ 1-A (2*(n*(1-p))-L n) ≤ symRate n := by
  have a := o.half_order (p:=1-p) (by linarith)
  refine ⟨o.small_dc (by linarith [o.pos]),A_above_error.trans ?_⟩
  exact exp_le_exp.mpr (by linarith only [a,o.pos])

lemma RateOrder.transition_weight (o : RateOrder n) {b : ℝ}
    (hb : b ∈ Set.Icc (0:ℝ) 1) (h : p ≤ 1/2 → 1-b ≤ 2*symRate n) :
    |(F (2*n*p-K₂ n) - transition n (2*n*p) 1)*(1-b)| ≤ 2*symRate n := by
  have a := F_unit (2*n*p-K₂ n)
  have g := o.transition_unit (2*n*p) zero_le_one
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hb.2)]
  rcases le_total p (1/2) with v|v
  · have y : |F (2*n*p-K₂ n)-transition n (2*n*p) 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [a.1,a.2,g.1,g.2]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hb.2) y).trans (h v)
  · apply (mul_le_of_le_one_right (abs_nonneg _) (show 1-b ≤ 1 by linarith [hb.1])).trans
    have t : 6*L n ≤ 2*n*p := by linarith only [o.half_order v]
    have z := o.late_transition t (δ:=1) le_rfl
    have e := o.F₂_tail (D:=2*n*p) (by linarith [o.pos])
    rw [abs_le]
    constructor <;> linarith only [a.2,g.2,z,e,o.inv,symRate_pos n]

theorem ProfileOrder.directed_transition (o : ProfileOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law true n p Core - transition n (2*n*p) 1*Dcore (n*(1-p))| ≤ 44*secondCost n ∧
    |law true n p Rigid - transition n (2*n*p) 1*A (2*(n*(1-p))-L n)| ≤
      129*overlapCost n := by
  have f := o.transition_unit (2*n*p) zero_le_one
  have g := dc_unit (mul_nonneg o.hn.le (sub_nonneg.mpr hp.2.le))
  have r := A_unit (2*(n*(1-p))-L n)
  have v := second_le_overlap n
  have w := o.cost_pos
  rw [abs_le,abs_le]
  rcases le_total p (1/2) with h|h
  · have a := abs_le.mp (o.sparse_transfer hp h)
    have b := abs_le.mp (o.sparse_rigid_transition hp h)
    have u := product_gap f g
    have y := product_gap f r
    have e := o.dense_factors h
    exact ⟨by constructor <;> linarith only [a.1,a.2,u.1,u.2,e.1,o.cost_sym,w],
      by constructor <;> linarith only [b.1,b.2,y.1,y.2,e.2,o.cost_sym,w,v]⟩
  · have a := abs_le.mp ((o.dense p ⟨h,hp.2.le⟩).trans o.order_cost)
    have b := abs_le.mp (o.dense_rigid_cost hp h)
    have u := product_gap g f
    have y := product_gap r f
    have e := o.late_transition (D:=2*n*p) (δ:=1) (by linarith only [o.half_order h]) le_rfl
    exact ⟨by constructor <;> linarith only [a.1,a.2,u.1,u.2,e,w,o.cost_inv],
      by constructor <;> linarith only [b.1,b.2,y.1,y.2,e,w,v,o.cost_inv]⟩

end RT
