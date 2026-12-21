module

public import RandomThresholds.RefinedCore

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateOrder.rigid_gap₂ (o : RateOrder n) {a u r D : ℝ}
    (b : Bounds a u r) (ha : |a - A (D-L n)| ≤ 40*symRate n)
    (hu : |u - F (D-K₂ n)| ≤ 64*(1/L n)) :
    |r - F (D-K₂ n)| ≤ 105*(1/L n) := by
  have e := abs_le.mp hu
  have g := (abs_le.mp ha).1
  have s := o.residual_pos
  rw [abs_le]
  refine ⟨?_,by linarith only [e.2,b.snd,s]⟩
  rcases le_total (exp (-(D-L n))) (slowRate n) with h|h
  · have y := (pow_le_pow_left₀ (exp_pos _).le h 2).trans o.slow_sq
    linarith only [b.low,e.1,g,A_above_square (D-L n),y,o.small]
  · have f : F (D-K₂ n) ≤ 1/L n := by
      apply (curveF.mono (sub_le_sub_left o.K_le_K₂ D)).trans
      rw [o.F_eq,show 1/L n = exp (-log (L n)) by rw [exp_neg,exp_log o.pos,one_div]]
      apply exp_le_exp.mpr
      rw [slowRate,div_le_iff₀ o.pos] at h
      linarith
    linarith only [f,b.nn,s]

theorem TableOrder.rigid_G₂ (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law false n p Rigid - F (n*min p (1-p)-K₂ n)| ≤ 105*(1/L n) := by
  have h := asym_uniform_error false o.size o.large hp
  simp [b] at h
  apply o.rigid_gap₂ (graph_bounds o.order2 (Set.Ioo_subset_Icc_self hp)) h
  have e := o.graph_rate₂ hp
  rwa [sub_right_comm,sub_sub]

lemma TableOrder.rigid_D_sparse₂ (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) : |law true n p Rigid - F (2*n*p-K₂ n)| ≤ 105*(1/L n) := by
  have a := asym_uniform_error true o.size o.large hp
  rw [min_eq_left (by linarith : p ≤ 1-p)] at a
  simp [b] at a
  apply o.rigid_gap₂ (law_bounds true n (Set.Ioo_subset_Icc_self hp)) a
  exact (o.directed_sparse₂ hp h).trans (by linarith [o.residual_pos])

lemma TableOrder.rigid_D_dense₂ (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : 1/2 ≤ p) : |law true n p Rigid - A (2*(n*(1-p))-L n)| ≤ 43*(1/L n) := by
  have a := asym_uniform_error true o.size o.large hp
  rw [min_eq_right (by linarith : 1-p ≤ p)] at a
  simp only [b,↓reduceIte,Nat.cast_ofNat,mul_assoc,abs_le] at a
  have g := law_bounds true n (Set.Ioo_subset_Icc_self hp)
  have s := o.residual_pos
  rw [abs_le]
  refine ⟨?_,by linarith only [g.fst,a.2,o.small,s]⟩
  rcases le_total (2*(n*(1-p))) (99/100*L n) with v|v
  · have e := A_below_rate (d:=true) (p:=1-p) (n:=n) (by rwa [trial_D,mul_assoc])
    rw [trial_D,mul_assoc] at e
    linarith only [e,o.small,s,g.nn]
  · have e := (abs_le.mp ((o.dense p ⟨h,hp.2.le⟩).trans o.residual_fine)).1
    linarith only [o.dc_close₂ v,g.low,a.1,o.small,e]

theorem TableOrder.rigid_D₂ (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law true n p Rigid - F (2*n*p-K₂ n)*A (2*(n*(1-p))-L n)| ≤ 106*(1/L n) := by
  have f := F_unit (2*n*p-K₂ n)
  have a := A_unit (2*(n*(1-p))-L n)
  rw [abs_le]
  rcases le_total p (1/2) with h|h
  · have g := abs_le.mp (o.rigid_D_sparse₂ hp h)
    have e := product_gap f a
    have w : exp (-(2*(n*(1-p))-L n)) ≤ symRate n :=
      exp_le_exp.mpr (by linarith only [o.half_order (p:=1-p) (by linarith),o.pos])
    have y := (A_above_error.trans w).trans o.small
    constructor <;> linarith only [e.1,e.2,g.1,g.2,y,o.residual_pos]
  · have g := abs_le.mp (o.rigid_D_dense₂ hp h)
    have e := product_gap a f
    have y := o.F₂_tail (D:=2*n*p) (by linarith only [o.half_order h,o.pos])
    constructor <;> linarith only [e.1,e.2,g.1,g.2,y,o.residual_inv,o.residual_pos]

def RefinedTableWithin (n : ℕ) (r ε : ℝ) : Prop :=
  let z := n*min r (1-r)
  let x := 2*n*r-K₂ n
  let t := n*(1-r)
  |law false n r Asym - A (z-L n)| < ε ∧
  |law true n r Asym - A (2*z-L n)| < ε ∧
  |law false n r Core - (F (z-K₂ n)+r^(n.choose 2))| < ε ∧
  |law true n r Core - F x * Dcore t| < ε ∧
  |law false n r Rigid - F (z-K₂ n)| < ε ∧
  |law true n r Rigid - F x * A (2*t-L n)| < ε

theorem TableOrder.table_rate₂ (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    RefinedTableWithin n p (107*(1/L n)) := by
  have s := o.residual_pos
  have g := asym_uniform_error false o.size o.large hp
  have d := asym_uniform_error true o.size o.large hp
  simp [b,mul_assoc] at g d
  exact ⟨g.trans_lt (by linarith [o.small]),d.trans_lt (by linarith [o.small]),
    (o.graph_rate₂ hp).trans_lt (by linarith),(o.directed_rate₂ hp).trans_lt (by linarith),
    (o.rigid_G₂ hp).trans_lt (by linarith),(o.rigid_D₂ hp).trans_lt (by linarith)⟩

end RT
