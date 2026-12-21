module

public import RandomThresholds.UniformTransfer

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

def overlapCost (n : ℕ) := secondCost n + slowRate n^2

lemma second_le_overlap (n : ℕ) : secondCost n ≤ overlapCost n :=
  le_add_of_nonneg_right (sq_nonneg _)

lemma overlapCost_scaled : Tendsto (fun n => L n * overlapCost n) atTop (𝓝 0) := by
  have v := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ll_top
  have a := secondCost_scaled.add v
  rw [add_zero] at a
  apply a.congr'
  filter_upwards [rate_order_eventual] with n o
  rw [Function.comp_apply,exp_neg,exp_log o.pos,overlapCost,slowRate]
  have := o.pos
  field_simp

lemma RateOrder.overlap_pos (o : RateOrder n) : 0 < overlapCost n :=
  o.cost_pos.trans_le (second_le_overlap n)

lemma RateOrder.early_transition (o : RateOrder n) {D δ : ℝ} (hδ : 0 ≤ δ)
    (h : 4*slowRate n ≤ exp (-(D-L n))) : transition n D δ ≤ 1/L n^2 := by
  rw [transition]
  split
  · positivity
  · rename_i e
    have g : L n/2 ≤ D+δ := by linarith only [o.pos,e,hδ]
    have b : 2*log (L n) ≤ (D+δ)*exp (-(D-L n)) := by
      have y := mul_le_mul g h (by linarith only [o.slow_pos]) (by linarith only [g,o.pos])
      have t := o.pos
      have w : L n*slowRate n = log (L n) := by rw [slowRate,mul_div_cancel₀ _ t.ne']
      linarith only [y,w]
    rw [proxy,one_div,← exp_log (pow_pos o.pos 2),← exp_neg,log_pow]
    rw [Nat.cast_ofNat]
    exact exp_le_exp.mpr (neg_le_neg b)

lemma RateOrder.rigid_transition (o : RateOrder n) {a u r D δ : ℝ}
    (b : Bounds a u r) (ha : |a-A (D-L n)| ≤ 40*symRate n)
    (hu : |u-transition n D δ| ≤ 88*secondCost n) (hδ : 0 ≤ δ) :
    |r-transition n D δ| ≤ 128*overlapCost n := by
  have e := abs_le.mp hu
  have g := (abs_le.mp ha).1
  have s := o.cost_pos
  rw [abs_le]
  refine ⟨?_,by linarith only [e.2,b.snd,s,second_le_overlap n]⟩
  rcases le_total (exp (-(D-L n))) (4*slowRate n) with h|h
  · have y := pow_le_pow_left₀ (exp_pos _).le h 2
    rw [overlapCost]
    linarith only [b.low,e.1,g,A_above_square (D-L n),y,o.cost_sym,sq_nonneg (slowRate n)]
  · linarith only [o.early_transition hδ h,b.nn,cost_sq n,second_le_overlap n,s]

theorem ProfileOrder.graph_rigid_transition (o : ProfileOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law false n p Rigid - transition n (n*min p (1-p)) (graphShift p)| ≤
      128*overlapCost n := by
  have h := asym_uniform_error false o.size o.large hp
  simp [b] at h
  apply o.rigid_transition (graph_bounds o.order2 (Set.Ioo_subset_Icc_self hp)) h _ (graphShift_mem p).1
  have e := o.graph_transition hp
  rwa [sub_right_comm,sub_sub]

lemma ProfileOrder.sparse_rigid_transition (o : ProfileOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) :
    |law true n p Rigid - transition n (2*n*p) 1| ≤ 128*overlapCost n := by
  have a := asym_uniform_error true o.size o.large hp
  rw [min_eq_left (by linarith : p ≤ 1-p)] at a
  simp [b] at a
  apply o.rigid_transition (law_bounds true n (Set.Ioo_subset_Icc_self hp)) a _ zero_le_one
  exact (o.sparse_transfer hp h).trans (by linarith only [o.cost_pos])

end RT
