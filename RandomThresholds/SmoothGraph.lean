module

public import RandomThresholds.ProductFactors

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

def graphSmoothCore (n : ℕ) (p : ℝ) :=
  proxy n (n*p) 1 * proxy n (n*(1-p)) 0 + p^(n.choose 2)*(1-p^(n.choose 2))

def graphSmoothRigid (n : ℕ) (p : ℝ) :=
  proxy n (n*p) 1 * (A (n*(1-p)-L n) * proxy n (n*(1-p)) 0)

lemma RateOrder.smooth_core_shift (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |graphSmoothCore n p - (transition n (n*min p (1-p)) (graphShift p) + p^(n.choose 2))|
      ≤ 4*symRate n := by
  have a := proxy_unit n (mul_pos o.hn hp.1).le zero_le_one
  have b := proxy_unit n (mul_pos o.hn (flip_open hp).1).le (δ:=0) le_rfl
  have u := symRate_pos n
  rw [graphSmoothCore,graphShift,abs_le]
  split
  · rename_i h
    rw [min_eq_left (by linarith : p ≤ 1-p)]
    have v := abs_le.mp (o.proxy_one_diff (mul_pos o.hn hp.1).le)
    have w := o.proxy_late (o.half_high (p:=1-p) (by linarith)) (δ:=0) zero_le_one
    have t := o.full_small hp h
    have y := mul_le_of_le_one_right (pow_nonneg hp.1.le (n.choose 2))
      (pow_le_one₀ hp.1.le hp.2.le (n:=n.choose 2))
    have z := product_gap a b
    constructor <;> linarith only [v.1,v.2,w,t,y,z.1,z.2,u,sq_nonneg (p^(n.choose 2))]
  · rename_i h
    rw [min_eq_right (by linarith : 1-p ≤ p)]
    have v := abs_le.mp (o.remove_cut (Set.Ioo_subset_Icc_self hp))
    have w := o.proxy_late (o.half_high (p:=p) (by linarith)) (δ:=1) le_rfl
    have z := product_gap b a
    constructor <;> linarith only [v.1,v.2,w,z.1,z.2,u]

lemma RateOrder.smooth_rigid_shift (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |graphSmoothRigid n p - graphJoint n p| ≤ 4*symRate n := by
  have a := proxy_unit n (mul_pos o.hn hp.1).le zero_le_one
  have b := proxy_unit n (mul_pos o.hn (flip_open hp).1).le (δ:=0) le_rfl
  have f := A_unit (n*(1-p)-L n)
  have y := product_gap f b
  have g : A (n*(1-p)-L n) * proxy n (n*(1-p)) 0 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg f.1 b.1,by linarith only [y.1,f.2]⟩
  have u := symRate_pos n
  rw [graphSmoothRigid,graphJoint,abs_le]
  split
  · rename_i h
    have v := abs_le.mp (o.proxy_one_diff (mul_pos o.hn hp.1).le)
    have w := o.proxy_late (o.half_high (p:=1-p) (by linarith)) (δ:=0) zero_le_one
    have r := o.A_late (o.half_order (p:=1-p) (by linarith))
    have z := product_gap a g
    constructor <;> linarith only [v.1,v.2,w,r,y.2,z.1,z.2,u]
  · rename_i h
    have v := abs_le.mp (o.proxy_zero_weighted (1-p) (flip_open hp).1.le)
    have w := o.proxy_late (o.half_high (p:=p) (by linarith)) (δ:=1) le_rfl
    have z := product_gap g a
    constructor <;> linarith only [v.1,v.2,w,z.1,z.2,u]

theorem PowerOrder.smooth_graph (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law false n p Core - graphSmoothCore n p| ≤ 92*powerCost n ∧
    |law false n p Rigid - graphSmoothRigid n p| ≤ 104*powerCost n := by
  have a := abs_le.mp (o.graph_transition hp)
  have b := abs_le.mp (o.graph_joint hp)
  have u := abs_le.mp (o.smooth_core_shift hp)
  have v := abs_le.mp (o.smooth_rigid_shift hp)
  rw [abs_le,abs_le]
  exact ⟨by constructor <;> linarith only [a.1,a.2,u.1,u.2,power_sym n],
    by constructor <;> linarith only [b.1,b.2,v.1,v.2,power_sym n]⟩

end RT
