module

public import RandomThresholds.PeakConvergence

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

open DegreeRow

theorem refined_peak_iff (i : DegreeRow) {p : ℕ → ℝ} (hp : Valid p) :
    Tendsto (fun n => L n*|refinedBias i n (p n)|) atTop (𝓝 (peakValue 1)) ↔
    (∀ᶠ n in atTop, rowShift i (p n) = 1) ∧
      Tendsto (fun n => rowOffset i n (p n)) atTop (𝓝 (peakOffset 1)) := by
  rw [refined_abs_limit i hp]
  have b := peak_convergence (δ:=1) (u:=fun n => rowOffset i n (p n)) zero_le_one
  constructor
  · intro g
    have h : peakValue 0 < peakValue 1 :=
      peak_strictMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_lt_one
    have e : ∀ᶠ n in atTop, rowShift i (p n) = 1 := by
      filter_upwards [g.eventually (lt_mem_nhds h)] with n hn
      have v : rowShift i (p n) = 0 ∨ rowShift i (p n) = 1 := by
        cases i <;> simp [rowShift,graphShift] <;> exact lt_or_ge _ _
      rcases v with v|v
      · rw [v] at hn
        exact False.elim ((profile_maximum le_rfl _).1.not_gt hn)
      · exact v
    exact ⟨e,b.mp (g.congr' (e.mono fun n hn => by rw [hn]))⟩
  · rintro ⟨e,k⟩
    exact (b.mpr k).congr' (e.mono fun n hn => by simp only [hn])

theorem refined_sparse_peak_iff (i : DegreeRow) {p : ℕ → ℝ} (hp : Valid p) :
    Tendsto (fun n => L n*|refinedBias i n (p n)|) atTop (𝓝 (peakValue 1)) ↔
      Tendsto (fun n =>
        (match i with
        | graphCore | graphRigid => n*p n
        | digraphCore | digraphRigid => 2*n*p n) - K n) atTop (𝓝 (peakOffset 1)) := by
  have f : (∀ᶠ n in atTop, graphShift (p n) = 1) ∧
      Tendsto (fun n => n*min (p n) (1-p n)-K n) atTop (𝓝 (peakOffset 1)) ↔
      Tendsto (fun n => n*p n-K n) atTop (𝓝 (peakOffset 1)) := by
    constructor
    · rintro ⟨h,g⟩
      apply g.congr'
      filter_upwards [h] with n hn
      have a : p n ≤ 1/2 := by
        by_contra v
        rw [graphShift,ite_eq_right v] at hn
        exact zero_ne_one hn
      rw [min_eq_left (by linarith : p n ≤ 1-p n)]
    · intro g
      have y : ∀ᶠ n in atTop, p n ≤ 1/2 := by
        filter_upwards [within_critical (D:=fun n => n*p n) g,rate_order_eventual] with n a o
        apply le_of_mul_le_mul_left _ o.hn
        linarith only [a.2,o.big,o.bulk,o.pos]
      refine ⟨y.mono fun n hn => ite_eq_left hn,g.congr' ?_⟩
      filter_upwards [y] with n hn
      rw [min_eq_left (by linarith : p n ≤ 1-p n)]
  rw [refined_peak_iff i hp]
  cases i <;> simp only [rowShift,rowOffset] <;> first | exact f | simp

def shiftedPeak (i : DegreeRow) (n : ℕ) : ℝ :=
  if RateOrder n then
    match i with
    | graphCore | graphRigid => (K n+peakOffset 1)/n
    | digraphCore | digraphRigid => (K n+peakOffset 1)/n/2
  else 1/2

lemma shiftedPeak_valid (i : DegreeRow) : Valid (shiftedPeak i) := by
  intro n
  rw [shiftedPeak.eq_def]
  split
  · rename_i o
    have a := (o.peak_param (peak_spec zero_le_one).1).1
    cases i <;> simp only <;> constructor <;> linarith [a.1,a.2]
  · norm_num

theorem refined_peak_attained (i : DegreeRow) :
    Tendsto (fun n => L n * |refinedBias i n (shiftedPeak i n)|) atTop (𝓝 (peakValue 1)) := by
  apply (refined_sparse_peak_iff i (shiftedPeak_valid i)).mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [rate_order_eventual] with n o
  have a := (o.peak_param (peak_spec zero_le_one).1).2.2
  cases i <;> simp only [shiftedPeak,ite_eq_left o] <;> linarith only [a]

end RT
