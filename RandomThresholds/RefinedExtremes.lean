module

public import RandomThresholds.ProfileMaximum

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

open DegreeRow

def refinedError (n : ℕ) : ℝ :=
  sInf {ε : ℝ | ∀ p ∈ Set.Ioo (0:ℝ) 1, RefinedTableWithin n p ε}

lemma RateOrder.profile_allowance (o : RateOrder n) :
    40*(L n*symRate n) ≤ profileCost n := by
  have l := o.pos
  have v := mul_le_mul_of_nonneg_left (o.cost_sym.trans (second_le_overlap n)) l.le
  rw [profileCost]
  linarith only [v,mul_pos l (symRate_pos n),o.slow_pos]

lemma RateOrder.profileCost_pos (o : RateOrder n) : 0 < profileCost n :=
  lt_of_lt_of_le (by have := o.pos; have := symRate_pos n; positivity) o.profile_allowance

lemma ProfileOrder.bias_upper (o : ProfileOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (i : DegreeRow) :
    L n*|refinedBias i n p| ≤ peakValue 1 + profileCost n := by
  have h := rowShift_mem i p
  have e := (profile_maximum h.1 (rowOffset i n p)).1.trans
    (peak_strictMono.monotoneOn h.1 (show (1:ℝ) ∈ Set.Ici 0 from zero_le_one) h.2)
  have b := abs_abs_sub_abs_le (L n*refinedBias i n p) (profile (rowShift i p) (rowOffset i n p))
  have r := (abs_le.mp (b.trans (o.bias_profile i hp))).2
  rw [abs_mul,abs_of_pos o.pos] at r
  linarith only [e,r]

lemma ProfileOrder.refined_upper (o : ProfileOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    RefinedTableWithin n p ((peakValue 1+2*profileCost n)/L n) := by
  have w : 40*symRate n < (peakValue 1+2*profileCost n)/L n := by
    rw [lt_div_iff₀ o.pos]
    linarith only [o.profile_allowance,o.profileCost_pos,peakValue_pos zero_le_one]
  have a := asym_uniform_error false o.size o.large hp
  have d := asym_uniform_error true o.size o.large hp
  simp [b,mul_assoc] at a d
  have e (i : DegreeRow) : |refinedBias i n p| < (peakValue 1+2*profileCost n)/L n := by
    rw [lt_div_iff₀ o.pos]
    linarith only [o.bias_upper hp i,o.profileCost_pos]
  refine ⟨a.trans_lt w,d.trans_lt w,?_,?_,?_,?_⟩
  · rw [abs_sub_comm]; exact e graphCore
  · rw [abs_sub_comm]; exact e digraphCore
  · rw [abs_sub_comm]; exact e graphRigid
  · rw [abs_sub_comm]; exact e digraphRigid

lemma RateOrder.peak_param (o : RateOrder n) {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 2) :
    (K n+x)/n ∈ Set.Ioo (0:ℝ) 1 ∧ (K n+x)/n ≤ 1/2 ∧ n*((K n+x)/n) = K n+x := by
  have a := div_pos (add_pos o.K_pos hx.1) o.hn
  have b : (K n+x)/n ≤ 1/2 := by
    rw [div_le_iff₀ o.hn]
    linarith only [o.big,o.bulk,o.loggap,o.large,hx.2]
  exact ⟨⟨a,by linarith⟩,b,mul_div_cancel₀ _ o.hn.ne'⟩

lemma ProfileOrder.refined_lower (o : ProfileOrder n) {ε : ℝ}
    (h : ∀ p ∈ Set.Ioo (0:ℝ) 1, RefinedTableWithin n p ε) :
    (peakValue 1-profileCost n)/L n ≤ ε := by
  obtain ⟨hp,hs,he⟩ := o.peak_param (peak_spec zero_le_one).1
  let q := (K n+peakOffset 1)/n
  have a := o.bias_profile graphCore hp
  have x : rowOffset graphCore n q = peakOffset 1 := by
    change n*min q (1-q)-K n = _
    rw [min_eq_left (by unfold q;linarith : q ≤ 1-q)]
    exact sub_eq_of_eq_add' he
  have y : rowShift graphCore q = 1 := ite_eq_left hs
  rw [x,y,← peakValue,abs_le] at a
  have t : |refinedBias graphCore n q| < ε := by
    rw [refinedBias,abs_sub_comm]
    exact (h _ hp).2.2.1
  rw [div_le_iff₀ o.pos]
  linarith only [a.1,mul_lt_mul_of_pos_left (abs_lt.mp t).2 o.pos]

end RT
