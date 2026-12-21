module

public import RandomThresholds.DirectedRate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateOrder.rigid_gap (o : RateOrder n) {a u r D : ℝ}
    (b : Bounds a u r) (ha : |a - A (D-L n)| ≤ 40*symRate n)
    (hu : |u - F (D-K n)| ≤ 64*slowRate n) :
    |r - F (D-K n)| ≤ 105*slowRate n := by
  have e := abs_le.mp hu
  have g := (abs_le.mp ha).1
  have s := o.slow_pos
  rw [abs_le]
  refine ⟨?_,by linarith only [e.2,b.snd,s]⟩
  rcases le_total (exp (-(D-L n))) (slowRate n) with h|h
  · linarith only [b.low,e.1,g,A_above_error (x:=D-L n),h,o.sym_le]
  · have f : F (D-K n) ≤ 1/L n := by
      rw [o.F_eq,show 1/L n = exp (-log (L n)) by rw [exp_neg,exp_log o.pos,one_div]]
      apply exp_le_exp.mpr
      rw [slowRate,div_le_iff₀ o.pos] at h
      linarith
    linarith only [f,b.nn,o.scale,s]

theorem TableOrder.rigid_G (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law false n p Rigid - F (n*min p (1-p)-K n)| ≤ 105*slowRate n := by
  have h := asym_uniform_error false o.size o.large hp
  simp [b] at h
  apply o.rigid_gap (graph_bounds o.order2 (Set.Ioo_subset_Icc_self hp)) h
  have e := o.graph_rate hp
  rwa [sub_right_comm,sub_sub]

lemma A_unit (x : ℝ) : A x ∈ Set.Icc (0:ℝ) 1 := ⟨(curveA.pos _).le,(curveA.lt _).le⟩

lemma TableOrder.rigid_D_sparse (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) : |law true n p Rigid - F (2*n*p-K n)| ≤ 105*slowRate n := by
  have a := asym_uniform_error true o.size o.large hp
  rw [min_eq_left (by linarith : p ≤ 1-p)] at a
  simp [b] at a
  apply o.rigid_gap (law_bounds true n (Set.Ioo_subset_Icc_self hp)) a
  exact (o.directed_sparse hp h).trans (by linarith [o.slow_pos])

lemma TableOrder.rigid_D_dense (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : 1/2 ≤ p) : |law true n p Rigid - A (2*(n*(1-p))-L n)| ≤ 43*slowRate n := by
  have a := asym_uniform_error true o.size o.large hp
  rw [min_eq_right (by linarith : 1-p ≤ p)] at a
  simp only [b,↓reduceIte,Nat.cast_ofNat,mul_assoc,abs_le] at a
  have g := law_bounds true n (Set.Ioo_subset_Icc_self hp)
  have s := o.slow_pos
  rw [abs_le]
  refine ⟨?_,by linarith only [g.fst,a.2,o.sym_le,s]⟩
  rcases le_total (2*(n*(1-p))) (99/100*L n) with v|v
  · have e := A_below_rate (d:=true) (p:=1-p) (n:=n) (by rwa [trial_D,mul_assoc])
    rw [trial_D,mul_assoc] at e
    linarith only [e,o.sym_le,s,g.nn]
  · have e := (abs_le.mp ((o.dense p ⟨h,hp.2.le⟩).trans o.fine)).1
    linarith only [o.dc_close v,g.low,a.1,o.sym_le,e]

theorem TableOrder.rigid_D (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law true n p Rigid - F (2*n*p-K n)*A (2*(n*(1-p))-L n)| ≤ 106*slowRate n := by
  have f := F_unit (2*n*p-K n)
  have a := A_unit (2*(n*(1-p))-L n)
  rw [abs_le]
  rcases le_total p (1/2) with h|h
  · have g := abs_le.mp (o.rigid_D_sparse hp h)
    have e := product_gap f a
    have w : exp (-(2*(n*(1-p))-L n)) ≤ symRate n :=
      exp_le_exp.mpr (by linarith only [o.half_order (p:=1-p) (by linarith),o.pos])
    have y := (A_above_error.trans w).trans o.sym_le
    constructor <;> linarith only [e.1,e.2,g.1,g.2,y,o.slow_pos]
  · have g := abs_le.mp (o.rigid_D_dense hp h)
    have e := product_gap a f
    have y := o.F_upper_tail (D:=2*n*p) (by linarith only [o.half_order h,o.pos])
    constructor <;> linarith only [e.1,e.2,g.1,g.2,y,o.inv_le,o.slow_pos]

end RT
