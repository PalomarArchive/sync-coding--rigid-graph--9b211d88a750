module

public import RandomThresholds.WorstError

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateOrder.normalize_error (o : RateOrder n) {x y a b : ℝ}
    (h : x ∈ Set.Icc (slowRate n*y - a*(1/L n)) (slowRate n*y + b*(1/L n))) :
    x/slowRate n ∈ Set.Icc (y-a/log (L n)) (y+b/log (L n)) := by
  have l := o.pos
  have t : 0 < log (L n) := by linarith only [o.ll]
  constructor
  · rw [le_div_iff₀ o.slow_pos]
    apply le_trans _ h.1
    apply le_of_eq
    rw [slowRate]
    field_simp
  · rw [div_le_iff₀ o.slow_pos]
    apply h.2.trans
    apply le_of_eq
    rw [slowRate]
    field_simp

lemma normalize_limit {v w : ℕ → ℝ} {a b y : ℝ}
    (hw : Tendsto w atTop (𝓝 y))
    (h : ∀ᶠ n in atTop, v n ∈ Set.Icc (slowRate n*w n - a*(1/L n))
      (slowRate n*w n + b*(1/L n))) :
    Tendsto (fun n => v n/slowRate n) atTop (𝓝 y) := by
  have g : ∀ᶠ n in atTop, v n / slowRate n ∈
      Set.Icc (w n-a/log (L n)) (w n+b/log (L n)) := by
    filter_upwards [rate_order_eventual,h] with n o e using o.normalize_error e
  have l := hw.sub (tendsto_const_nhds (x:=a) |>.div_atTop ll_top)
  have u := hw.add (tendsto_const_nhds (x:=b) |>.div_atTop ll_top)
  rw [sub_zero] at l
  rw [add_zero] at u
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l u (g.mono fun _ e => e.1) (g.mono fun _ e => e.2)

/-- The best uniform absolute error in the six original entries is asymptotic
to log(log n)/(e log n). The graph core entry already forces this error. -/
theorem sharp_table_rate : Tendsto (fun n => tableError n / slowRate n) atTop (𝓝 (exp (-1))) :=
  normalize_limit (w:=fun _ => exp (-1)) (a:=66) (b:=107) tendsto_const_nhds
    (table_order_eventual.mono fun _ h => h.table_error_bounds)

end RT
