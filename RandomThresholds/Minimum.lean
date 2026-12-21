module

public import RandomThresholds.Curves
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

noncomputable section
namespace RT
open Set Real

def slope (r : ℝ) := 1-r+(r-1/2)*exp (-2*r)

lemma slope_cont : Continuous slope := by unfold slope; fun_prop
lemma mu_cont : Continuous mu := by unfold mu; fun_prop

lemma slope_deriv (r : ℝ) : deriv slope r = -1+2*(1-r)*exp (-2*r) := by
  have h := hasDerivAt_id' r
  have e := (h.const_sub 1).add ((h.sub_const (1/2)).mul (h.const_mul (-2)).exp)
  change deriv _ r = _
  exact e.deriv.trans (by ring)

lemma mu_deriv (r : ℝ) : deriv mu r = 2*r*exp (-2*r)*slope r := by
  have h := hasDerivAt_id' r
  have e := (h.fun_pow 2).mul (((h.const_mul (-2)).exp).sub
    (((h.const_mul (-4)).exp).div_const 2))
  apply e.deriv.trans
  unfold slope
  simp only [Pi.sub_apply,show -4*r = -2*r + -2*r by ring,exp_add]
  norm_num
  ring

lemma slope_pos {r : ℝ} (hr : 0 ≤ r) (he : r ≤ 1) : 0 < slope r := by
  unfold slope
  rcases le_or_gt r (1/2) with h|h
  · have a := exp_le_one_iff.mpr (show -2*r ≤ 0 by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr a)]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr he)
      (mul_pos (sub_pos.mpr h) (exp_pos _))

lemma slope_anti : StrictAntiOn slope (Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) slope_cont.continuousOn
  rw [interior_Ici]
  intro r hr
  rw [slope_deriv]
  have e := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt (mem_Ioi.mp hr)))
    (exp_pos (-2*r)).le
  linarith

lemma slope_root : ∃ s ∈ Icc (1:ℝ) 2, slope s = 0 := by
  apply intermediate_value_Icc' (by norm_num : (1:ℝ) ≤ 2) slope_cont.continuousOn
  refine ⟨?_,(slope_pos zero_le_one le_rfl).le⟩
  have a := add_one_le_exp 4
  have g : exp (-4) ≤ 1/5 := by
    rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith
  unfold slope
  rw [show (-2:ℝ)*2 = -4 by norm_num]
  linarith

theorem unique_minimum : ∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧ slope s = 0 ∧
    (∀ r : ℝ, 0 ≤ r → slope r = 0 → r = s) ∧
    (∀ r : ℝ, 0 ≤ r → r ≠ s → Dcore s < Dcore r) := by
  obtain ⟨s,⟨hs,hs'⟩,hz⟩ := slope_root
  have sp : 0 ≤ s := zero_le_one.trans hs
  have l {r : ℝ} (hr : 0 ≤ r) (h : r < s) : 0 < slope r := by
    rcases le_total r 1 with e|e
    · exact slope_pos hr e
    · exact hz ▸ slope_anti e hs h
  have g {r : ℝ} (h : s < r) : slope r < 0 := by
    rw [← hz]
    exact slope_anti hs (hs.trans h.le) h
  have inc : StrictMonoOn mu (Icc 0 s) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) mu_cont.continuousOn
    rw [interior_Icc]
    intro r hr
    rw [mu_deriv]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hr.1) (exp_pos _)) (l hr.1.le hr.2)
  have dec : StrictAntiOn mu (Ici s) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) mu_cont.continuousOn
    rw [interior_Ici]
    intro r hr
    rw [mu_deriv]
    exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (by norm_num) (lt_of_le_of_lt sp (mem_Ioi.mp hr))) (exp_pos _))
      (g hr)
  refine ⟨s,lt_of_not_ge (fun h => (slope_pos sp h).ne' hz),hs',hz,?_,?_⟩
  · intro r hr he
    exact le_antisymm (le_of_not_gt fun h => (g h).ne he)
      (le_of_not_gt fun h => (l hr h).ne' he)
  · intro r hr ne
    apply exp_lt_exp.mpr
    apply neg_lt_neg
    rcases ne.lt_or_gt with a|a
    · exact inc ⟨hr,a.le⟩ ⟨sp,le_rfl⟩ a
    · exact dec (mem_Ici.mpr le_rfl) (mem_Ici.mpr a.le) a
end RT
