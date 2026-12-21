module

public import RandomThresholds.UniformDirectedCore

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

open DegreeRow

/-- In the complement regime an isolated vertex causes no obstruction to coreness. -/
def rowShift (i : DegreeRow) (p : ℝ) : ℝ :=
  match i with
  | graphCore | graphRigid => graphShift p
  | digraphCore | digraphRigid => 1

def rowDegree (i : DegreeRow) (n : ℕ) (p : ℝ) : ℝ :=
  match i with
  | graphCore | graphRigid => n*min p (1-p)
  | digraphCore | digraphRigid => 2*n*p

lemma rowShift_mem (i : DegreeRow) (p : ℝ) : rowShift i p ∈ Set.Icc (0:ℝ) 1 := by
  cases i <;> first | exact graphShift_mem p | exact ⟨zero_le_one,le_rfl⟩

lemma rowOffset_eq (i : DegreeRow) (n : ℕ) (p : ℝ) :
    rowOffset i n p = rowDegree i n p-K n := by cases i <;> rfl

def refinedBias (i : DegreeRow) (n : ℕ) (p : ℝ) : ℝ :=
  let y := rowDegree i n p - K₂ n
  match i with
  | graphCore => F y + p^(n.choose 2) - law false n p Core
  | graphRigid => F y - law false n p Rigid
  | digraphCore => F y*Dcore (n*(1-p)) - law true n p Core
  | digraphRigid => F y*A (2*(n*(1-p))-L n) - law true n p Rigid

lemma ProfileOrder.refined_gap (o : ProfileOrder n) (i : DegreeRow)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |refinedBias i n p - (F (rowDegree i n p-K₂ n) -
      transition n (rowDegree i n p) (rowShift i p))| ≤ 131*overlapCost n := by
  have v := second_le_overlap n
  have w := o.overlap_pos
  cases i <;> simp only [refinedBias,rowDegree,rowShift] <;> rw [abs_le]
  · have a := abs_le.mp (o.graph_transition hp)
    constructor <;> linarith only [a.1,a.2,v,w]
  · have a := abs_le.mp (o.graph_rigid_transition hp)
    constructor <;> linarith only [a.1,a.2,w]
  · have a := abs_le.mp (o.directed_transition hp).1
    have b := abs_le.mp (o.transition_weight (p:=p)
      (dc_unit (mul_nonneg o.hn.le (sub_nonneg.mpr hp.2.le))) (fun h => (o.dense_factors h).1))
    constructor <;> linarith only [a.1,a.2,b.1,b.2,v,w,o.cost_sym]
  · have a := abs_le.mp (o.directed_transition hp).2
    have b := abs_le.mp (o.transition_weight (p:=p)
      (A_unit (2*(n*(1-p))-L n)) (fun h => by linarith only [(o.dense_factors h).2,symRate_pos n]))
    constructor <;> linarith only [a.1,a.2,b.1,b.2,v,w,o.cost_sym]

def profileCost (n : ℕ) := 1000*slowRate n+131*(L n*overlapCost n)

theorem profileCost_zero : Tendsto profileCost atTop (𝓝 0) := by
  have g := (slowRate_zero.const_mul 1000).add (overlapCost_scaled.const_mul 131)
  rw [mul_zero,mul_zero,add_zero] at g
  exact g

theorem ProfileOrder.bias_profile (o : ProfileOrder n) (i : DegreeRow)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |L n*refinedBias i n p - profile (rowShift i p) (rowOffset i n p)| ≤ profileCost n := by
  have a := abs_le.mp (o.refined_gap i hp)
  have b := abs_le.mp (o.transition_profile (rowDegree i n p) (rowShift_mem i p))
  rw [abs_le,rowOffset_eq,profileCost]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left a.1 o.pos.le,
    mul_le_mul_of_nonneg_left a.2 o.pos.le,b.1,b.2]

/-- Uniform signed expansion over all four rows and all parameters, with no
convergence hypothesis on the parameter sequence. -/
theorem uniform_bias_profile {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1, ∀ i,
      |L n*refinedBias i n p - profile (rowShift i p) (rowOffset i n p)| < ε := by
  filter_upwards [profile_order_eventual,profileCost_zero.eventually (gt_mem_nhds hε)] with n o e
  exact fun _ hp i => (o.bias_profile i hp).trans_lt e

end RT
