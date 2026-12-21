module

public import RandomThresholds.SharpRate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

/-- The four entries that use the degree transition. -/
inductive DegreeRow where
  | graphCore | graphRigid | digraphCore | digraphRigid

open DegreeRow

def rowOffset (i : DegreeRow) (n : ℕ) (p : ℝ) : ℝ :=
  match i with
  | graphCore | graphRigid => n*min p (1-p)-K n
  | digraphCore | digraphRigid => 2*n*p-K n

/-- Original prediction minus exact probability. -/
def rowBias (i : DegreeRow) (n : ℕ) (p : ℝ) : ℝ :=
  let y := rowOffset i n p
  match i with
  | graphCore => F y + p^(n.choose 2) - law false n p Core
  | graphRigid => F y - law false n p Rigid
  | digraphCore => F y*Dcore (n*(1-p)) - law true n p Core
  | digraphRigid => F y*A (2*(n*(1-p))-L n) - law true n p Rigid

lemma shift_cost_nonneg (o : RateOrder n) (D : ℝ) : 0 ≤ F (D-K n)-F (D-K₂ n) :=
  sub_nonneg.mpr (curveF.mono (sub_le_sub_left o.K_le_K₂ D))

lemma RateOrder.dual_factor (o : RateOrder n)
    {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hs : p ≤ 1/2 → 1-b ≤ 2*(1/L n)) :
    (F (2*n*p-K n) - F (2*n*p-K₂ n))*b ∈
      Set.Icc (slowRate n*slopeF (2*n*p-K n)-4*(1/L n))
        (slowRate n*slopeF (2*n*p-K n)) := by
  have h := o.F_correction (2*n*p)
  have a := shift_cost_nonneg o (2*n*p)
  have m := (curveF.lt (2*n*p-K n)).le
  have l := (curveF.pos (2*n*p-K₂ n)).le
  have g := product_gap (a:=F (2*n*p-K n)-F (2*n*p-K₂ n)) ⟨a,by linarith⟩ hb
  refine ⟨?_,by linarith only [g.1,h.2]⟩
  rcases le_total p (1/2) with s|s
  · linarith only [h.1,g.2,hs s]
  · have e := o.F₂_tail (D:=2*n*p) (by linarith only [o.half_order s,o.pos])
    linarith only [e,h.1,m,mul_nonneg a hb.1,o.residual_inv,o.residual_pos]

theorem TableOrder.signed_error (o : TableOrder n) (i : DegreeRow)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    rowBias i n p ∈ Set.Icc (slowRate n*slopeF (rowOffset i n p) - 110*(1/L n))
      (slowRate n*slopeF (rowOffset i n p) + 110*(1/L n)) := by
  have g := o.F_correction (n*min p (1-p))
  have w := o.residual_pos
  cases i <;> simp only [rowBias,rowOffset]
  · have e := abs_le.mp (o.graph_rate₂ hp)
    constructor <;> linarith only [w,e.1,e.2,g.1,g.2]
  · have e := abs_le.mp (o.rigid_G₂ hp)
    constructor <;> linarith only [w,e.1,e.2,g.1,g.2]
  · have e := abs_le.mp (o.directed_rate₂ hp)
    have t := o.dual_factor (p:=p) (dc_unit (mul_nonneg o.hn.le (sub_nonneg.mpr hp.2.le))) (by
      intro h
      exact o.dc_close₂ (by linarith only [o.half_order (p:=1-p) (by linarith),o.pos]))
    constructor <;> linarith only [w,e.1,e.2,t.1,t.2]
  · have e := abs_le.mp (o.rigid_D₂ hp)
    have t := o.dual_factor (p:=p) (A_unit (2*(n*(1-p))-L n)) (by
      intro h
      have b : exp (-(2*(n*(1-p))-L n)) ≤ symRate n :=
        exp_le_exp.mpr (by linarith only [o.half_order (p:=1-p) (by linarith),o.pos])
      linarith only [A_above_error.trans b,o.small,w])
    constructor <;> linarith only [w,e.1,e.2,t.1,t.2]

end RT
