module

public import RandomThresholds.SlopePeak

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

theorem absolute_peak_iff (i : DegreeRow) {p : ℕ → ℝ} (hp : Valid p) :
    Tendsto (fun n => |rowBias i n (p n)|/slowRate n) atTop (𝓝 (exp (-1))) ↔
    Tendsto (fun n => rowOffset i n (p n)) atTop (𝓝 0) := by
  have e : Tendsto (fun n => |rowBias i n (p n)|/slowRate n - slopeF (rowOffset i n (p n)))
      atTop (𝓝 0) := by
    have g := (signed_error_approx i hp).abs
    rw [abs_zero] at g
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ g
    filter_upwards [rate_order_eventual] with n o
    have a := abs_abs_sub_abs_le (rowBias i n (p n)/slowRate n) (slopeF (rowOffset i n (p n)))
    rwa [abs_div,abs_of_pos o.slow_pos,abs_of_nonneg (slopeF_range _).1] at a
  constructor
  · intro h
    apply slopeF_peak.mp
    simpa only [sub_sub_cancel,sub_zero] using h.sub e
  · intro h
    have g := (signed_peak_iff i hp).mpr h
    have b := g.abs
    rw [abs_of_pos (exp_pos _)] at b
    apply b.congr'
    filter_upwards [rate_order_eventual] with n o
    rw [abs_div,abs_of_pos o.slow_pos]

/-- Explicit sequences witnessing the maximum in each of the four rows. -/
def peakParam (i : DegreeRow) (n : ℕ) :=
  if RateOrder n then
    match i with
    | .graphCore | .graphRigid => K n/n
    | .digraphCore | .digraphRigid => K n/n/2
  else 1/2

lemma peak_valid (i : DegreeRow) : Valid (peakParam i) := by
  intro n
  rw [peakParam.eq_def]
  split
  · rename_i o
    have a := o.midpoint.1
    cases i <;> simp only <;> constructor <;> linarith [a.1,a.2]
  · norm_num

theorem peak_attained (i : DegreeRow) :
    Tendsto (fun n => |rowBias i n (peakParam i n)|/slowRate n) atTop (𝓝 (exp (-1))) := by
  apply (absolute_peak_iff i (peak_valid i)).mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [rate_order_eventual] with n o
  have g := o.midpoint
  have a : K n/n ≤ 1-K n/n := by linarith [g.2.1]
  cases i <;> simp only [rowOffset,peakParam,ite_eq_left o,min_eq_left a] <;> linarith only [g.2.2]

end RT
