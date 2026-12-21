module

public import RandomThresholds.RefinedExtremes

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

theorem ProfileOrder.refined_error_bounds (o : ProfileOrder n) :
    L n*refinedError n ∈ Set.Icc (peakValue 1-profileCost n) (peakValue 1+2*profileCost n) := by
  let S := {ε : ℝ | ∀ p ∈ Set.Ioo (0:ℝ) 1, RefinedTableWithin n p ε}
  have a : (peakValue 1+2*profileCost n)/L n ∈ S := fun _ hp => o.refined_upper hp
  have b : (peakValue 1-profileCost n)/L n ∈ lowerBounds S := fun _ he => o.refined_lower he
  have u : refinedError n ≤ (peakValue 1+2*profileCost n)/L n := csInf_le ⟨_,b⟩ a
  have l : (peakValue 1-profileCost n)/L n ≤ refinedError n := le_csInf ⟨_,a⟩ b
  rw [le_div_iff₀ o.pos,mul_comm] at u
  rw [div_le_iff₀ o.pos,mul_comm] at l
  exact ⟨l,u⟩

/-- Exact first-order constant in the uniform error of the refined table. -/
theorem sharp_refined_rate :
    Tendsto (fun n => L n*refinedError n) atTop (𝓝 (peakValue 1)) := by
  have a := (tendsto_const_nhds (x:=peakValue 1)).sub profileCost_zero
  have b := (tendsto_const_nhds (x:=peakValue 1)).add (profileCost_zero.const_mul 2)
  rw [sub_zero] at a
  rw [mul_zero,add_zero] at b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' a b
    (profile_order_eventual.mono fun _ o => o.refined_error_bounds.1)
    (profile_order_eventual.mono fun _ o => o.refined_error_bounds.2)

lemma peakEq_iff {x : ℝ} : peakEq 1 x = 1 ↔ x*exp x = x+1 := by
  have a : exp (-x)*exp x = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  rw [← mul_left_inj' (exp_pos x).ne']
  unfold peakEq
  constructor <;> intro g <;> linarith only [g,a,congrArg (fun t : ℝ => x*t) a]

theorem sharp_refined_constant :
    ∃ a ∈ Set.Ioo (0:ℝ) 2, a*exp a = a+1 ∧
      (∀ x : ℝ, 0 ≤ x → x*exp x = x+1 → x = a) ∧
      Tendsto (fun n : ℕ => log n*refinedError n) atTop (𝓝 ((a+1)*slopeF a)) := by
  exact ⟨_,(peak_spec zero_le_one).1,peakEq_iff.mp (peak_spec zero_le_one).2,
    fun _ hx e => peak_unique zero_le_one hx (peakEq_iff.mpr e),sharp_refined_rate⟩

end RT
