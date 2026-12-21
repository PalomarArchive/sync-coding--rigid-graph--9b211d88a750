module

public import RandomThresholds.PoissonCut

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology Set
open scoped Classical

variable {a b δ : ℝ}

lemma poissonCut_mvt (m : ℕ) (P : ℕ → Prop) (h : a < b) :
    ∃ x ∈ Ioo a b, poissonCut m P b - poissonCut m P a =
      (poissonCut (m-1) (fun k => P (k+1)) x - poissonCut m P x)*(b-a) := by
  have cont : Continuous (poissonCut m P) :=
    continuous_iff_continuousAt.mpr fun x => (poissonCut_deriv m P x).continuousAt
  obtain ⟨x,hx,g⟩ := exists_hasDerivAt_eq_slope (poissonCut m P)
    (fun x => poissonCut (m-1) (fun k => P (k+1)) x - poissonCut m P x)
    h cont.continuousOn (fun x _ => poissonCut_deriv m P x)
  exact ⟨x,hx,((eq_div_iff (sub_pos.mpr h).ne').mp g).symm⟩

lemma poissonCut_lip_of_lt (m : ℕ) (P : ℕ → Prop) (ha : 0 ≤ a) (h : a < b) :
    |poissonCut m P b - poissonCut m P a| ≤ b-a := by
  obtain ⟨x,hx,e⟩ := poissonCut_mvt m P h
  have p := ha.trans hx.1.le
  have l := poissonCut_bounds (m-1) (fun k => P (k+1)) p
  have u := poissonCut_bounds m P p
  rw [e,abs_mul,abs_of_pos (sub_pos.mpr h)]
  exact mul_le_of_le_one_left (sub_nonneg.mpr h.le) (abs_le.mpr (by constructor <;> linarith))

theorem poissonCut_lip (m : ℕ) (P : ℕ → Prop) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |poissonCut m P a - poissonCut m P b| ≤ |a-b| := by
  rcases lt_trichotomy a b with h|h|h
  · rw [abs_sub_comm,abs_sub_comm a,abs_of_pos (sub_pos.mpr h)]
    exact poissonCut_lip_of_lt m P ha h
  · simp [h]
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact poissonCut_lip_of_lt m P hb h

/-- Compare an infinitesimal Poisson increment with one Bernoulli trial. -/
theorem poissonCut_step (m : ℕ) (P : ℕ → Prop) (ha : 0 ≤ a) (hd : 0 ≤ δ) :
    |poissonCut m P (a+δ) - ((1-δ)*poissonCut m P a +
      δ*poissonCut (m-1) (fun k => P (k+1)) a)| ≤ 2*δ^2 := by
  rcases hd.eq_or_lt with e|e
  · simp [← e]
  obtain ⟨x,hx,g⟩ := poissonCut_mvt m P (lt_add_of_pos_right a e)
  have l := abs_le.mp (poissonCut_lip_of_lt (m-1) (fun k => P (k+1)) ha hx.1)
  have u := abs_le.mp (poissonCut_lip_of_lt m P ha hx.1)
  have s : |(poissonCut (m-1) (fun k => P (k+1)) x - poissonCut m P x) -
      (poissonCut (m-1) (fun k => P (k+1)) a - poissonCut m P a)| ≤ 2*δ := by
    rw [abs_le]
    constructor <;> linarith only [l,u,hx.2]
  rw [add_sub_cancel_left] at g
  have f := mul_le_mul_of_nonneg_right s hd
  rw [← abs_of_nonneg hd,← abs_mul,abs_of_nonneg hd] at f
  rw [abs_le] at f ⊢
  constructor <;> linarith only [g,f]
end RT
