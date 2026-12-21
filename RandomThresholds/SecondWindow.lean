module

public import RandomThresholds.FineGraph

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma exp_tangent_bounds (u v : ℝ) :
    exp (-u) - exp (-v) ∈ Set.Icc ((v-u)*exp (-v)) ((v-u)*exp (-u)) := by
  have a := mul_le_mul_of_nonneg_right (add_one_le_exp (v-u)) (exp_pos (-v)).le
  have b := mul_le_mul_of_nonneg_right (add_one_le_exp (u-v)) (exp_pos (-u)).le
  rw [← exp_add,show v-u + -v = -u by ring] at a
  rw [← exp_add,show u-v + -u = -v by ring] at b
  constructor <;> linarith

lemma proxy_limit {D : ℕ → ℝ} {c : ℝ} (δ : ℝ)
    (h : Tendsto (fun n => D n-K n) atTop (𝓝 c)) :
    Tendsto (fun n => L n*(F (D n-K₂ n) - proxy n (D n) δ))
      atTop (𝓝 ((c+δ)*slopeF c)) := by
  let u := fun n => K n*exp (-(D n-L n))
  let v := fun n => (D n+δ)*exp (-(D n-L n))
  have eq (n : ℕ) (o : RateOrder n) : L n*exp (-(D n-L n)) = exp (-(D n-K n)) := by
    rw [K,show -(D n-(L n+log (L n))) = log (L n)+ -(D n-L n) by ring,exp_add,exp_log o.pos]
  have e := h.neg.rexp
  have a : Tendsto u atTop (𝓝 (exp (-c))) := by
    have g := K_ratio.mul e
    rw [one_mul] at g
    apply g.congr'
    filter_upwards [rate_order_eventual] with n o
    change K n/L n*exp (-(D n-K n)) = K n*exp (-(D n-L n))
    rw [← eq n o]
    have := o.pos
    field_simp
  have b : Tendsto (fun n => L n*(v n-u n)) atTop (𝓝 ((c+δ)*exp (-c))) := by
    apply ((h.add_const δ).mul e).congr'
    filter_upwards [rate_order_eventual] with n o
    dsimp only [v,u]
    rw [← eq n o]
    ring
  have w : Tendsto v atTop (𝓝 (exp (-c))) := by
    have f := (b.div_atTop log_top).add a
    rw [zero_add] at f
    apply f.congr'
    filter_upwards [rate_order_eventual] with n o
    change L n*(v n-u n)/L n+u n=v n
    rw [mul_div_cancel_left₀ _ o.pos.ne',sub_add_cancel]
  have low := b.mul w.neg.rexp
  have high := b.mul a.neg.rexp
  rw [show (c+δ)*slopeF c = (c+δ)*exp (-c)*exp (-exp (-c)) by unfold slopeF F;ring]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [rate_order_eventual] with n o
    rw [o.F₂_eq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_tangent_bounds (u n) (v n)).1 o.pos.le
  · filter_upwards [rate_order_eventual] with n o
    rw [o.F₂_eq,mul_assoc (L n) (v n-u n)]
    exact mul_le_mul_of_nonneg_left (exp_tangent_bounds (u n) (v n)).2 o.pos.le

end RT
