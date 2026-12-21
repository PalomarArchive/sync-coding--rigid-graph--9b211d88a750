module

public import RandomThresholds.ProfileShape

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateOrder.proxy_profile (o : RateOrder n) {δ D : ℝ}
    (hδ : δ ∈ Set.Icc (0:ℝ) 1) (hd : L n/2 ≤ D) :
    |L n*(F (D-K₂ n)-proxy n D δ) - profile δ (D-K n)| ≤ 1000*slowRate n := by
  let x := D-K n
  let u := K n*exp (-(D-L n))
  let v := (D+δ)*exp (-(D-L n))
  have l := o.pos
  have a := exp_pos (-x)
  have s := o.slow_pos
  have t : L n * exp (-(D-L n)) = exp (-x) := o.t_scale D
  have e : L n*(v-u) = (x+δ)*exp (-x) := by
    rw [← t]
    unfold x v u
    ring
  have hu : exp (-x)/2 ≤ u := by
    rw [← t]
    exact (show L n*exp (-(D-L n))/2 ≤ L n*exp (-(D-L n)) by
      have := exp_pos (-(D-L n)); nlinarith).trans
        (mul_le_mul_of_nonneg_right o.L_le_K (exp_pos _).le)
  have hv : exp (-x)/2 ≤ v := by
    rw [← t,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [hδ.1]) (exp_pos _).le
  have eu : |u-exp (-x)| = slowRate n*exp (-x) := by
    have g : u-exp (-x) = slowRate n*exp (-x) := by
      rw [← t]
      unfold u slowRate K
      field_simp
      ring
    rw [g,abs_of_pos (mul_pos s a)]
  have ev : |v-u| ≤ slowRate n*(exp (-x)^2+exp (-x)+1) := by
    have z := shift_weight x hδ
    rw [← e,abs_mul,abs_of_pos l] at z
    have f : |v-u| ≤ 1/L n * (exp (-x)^2+exp (-x)+1) := by
      rw [one_div,inv_mul_eq_div,le_div_iff₀ l,mul_comm]
      exact z
    exact f.trans (mul_le_mul_of_nonneg_right o.scale (by positivity))
  have au := profile_tangent hδ s.le hu (by
    rw [eu]; exact mul_le_mul_of_nonneg_left (by nlinarith) s.le)
  have av := profile_tangent hδ s.le hv ((abs_sub_le _ u _).trans (by linarith only [ev,eu]))
  rw [o.F₂_eq,proxy]
  have r := exp_tangent_bounds u v
  have low := mul_le_mul_of_nonneg_left r.1 l.le
  have high := mul_le_mul_of_nonneg_left r.2 l.le
  rw [← mul_assoc,e] at low high
  change |L n*(exp (-u)-exp (-v))-profile δ x| ≤ _
  rw [abs_le] at au av ⊢
  exact ⟨by linarith only [low,av.1],by linarith only [high,au.2]⟩

end RT
