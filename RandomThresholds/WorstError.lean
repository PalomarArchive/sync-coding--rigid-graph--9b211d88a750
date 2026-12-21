module

public import RandomThresholds.Correction

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

/-- The infimum of all simultaneous uniform absolute tolerances for the original table. -/
def tableError (n : ℕ) : ℝ :=
  sInf {ε : ℝ | ∀ p ∈ Set.Ioo (0:ℝ) 1, TableWithin n p ε}

lemma abs_shift_mul {a b c d e v : ℝ} (h : |a - b*d| < e)
    (g : |c-b| ≤ v) (hd : d ∈ Set.Icc (0:ℝ) 1) : |a - c*d| < v + e := by
  have t : |b*d-c*d| ≤ v := by
    rw [← sub_mul,abs_mul,abs_of_nonneg hd.1,abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) hd.2).trans g
  exact (abs_sub_le _ _ _).trans_lt (by linarith only [h,t])

theorem TableOrder.original_upper (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    TableWithin n p (slowRate n*exp (-1) + 107*(1/L n)) := by
  obtain ⟨a,b,c,d,e,f⟩ := o.table_rate₂ hp
  have s := mul_pos o.slow_pos (exp_pos (-1))
  have g := o.center_cost (n*min p (1-p))
  have v := o.center_cost (2*n*p)
  have w := dc_unit (mul_nonneg o.hn.le (sub_nonneg.mpr hp.2.le))
  refine ⟨a.trans_le (by linarith only [s]),b.trans_le (by linarith only [s]),?_,
    abs_shift_mul d v w,?_,abs_shift_mul f v (A_unit _)⟩
  · rw [abs_lt] at c ⊢
    constructor <;> linarith only [c.1,c.2,(abs_le.mp g).1,(abs_le.mp g).2]
  · rw [abs_lt] at e ⊢
    constructor <;> linarith only [e.1,e.2,(abs_le.mp g).1,(abs_le.mp g).2]

lemma RateOrder.midpoint (o : RateOrder n) :
    K n / (n:ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧ K n / (n:ℝ) ≤ 1/2 ∧ n*(K n / (n:ℝ)) = K n := by
  have a := div_pos o.K_pos o.hn
  have b : K n / (n:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ o.hn]
    linarith only [o.big,o.bulk,o.loggap,o.pos]
  exact ⟨⟨a,by linarith⟩,b,mul_div_cancel₀ _ o.hn.ne'⟩

lemma TableOrder.original_lower (o : TableOrder n) {ε : ℝ}
    (h : ∀ p ∈ Set.Ioo (0:ℝ) 1, TableWithin n p ε) :
    slowRate n*exp (-1) - 66*(1/L n) ≤ ε := by
  obtain ⟨hp,hs,he⟩ := o.midpoint
  have g := (h _ hp).2.2.1
  have f := o.graph_rate₂ hp
  have a := (o.F_correction (K n)).1
  rw [sub_self,slopeF_zero] at a
  rw [min_eq_left (by linarith : K n / n ≤ 1-K n / n),he,sub_self,abs_lt] at g
  rw [min_eq_left (by linarith : K n / n ≤ 1-K n / n),he,abs_le] at f
  linarith only [g.1,f.2,a]

theorem TableOrder.table_error_bounds (o : TableOrder n) :
    tableError n ∈ Set.Icc (slowRate n*exp (-1) - 66*(1/L n))
      (slowRate n*exp (-1) + 107*(1/L n)) := by
  let S := {ε : ℝ | ∀ p ∈ Set.Ioo (0:ℝ) 1, TableWithin n p ε}
  have a : slowRate n*exp (-1) + 107*(1/L n) ∈ S := fun _ hp => o.original_upper hp
  have b : slowRate n*exp (-1) - 66*(1/L n) ∈ lowerBounds S :=
    fun _ he => o.original_lower he
  exact ⟨le_csInf ⟨_,a⟩ b,csInf_le ⟨_,b⟩ a⟩

end RT
