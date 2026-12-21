module

public import RandomThresholds.AutoWindow

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

/-- Isolates on the sparser side control the full permutation group. -/
def IsoGroup (p : ℝ) (R : Network (Fin n)) :=
  autSet R = isoPerm (if p ≤ 1/2 then R else Comp R)

theorem RateOrder.aut_structure (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hd : 99/100*L n ≤ trialMean d n (min p (1-p))) :
    law d n p (fun R => ¬IsoGroup p R) ≤ 3*symRate n := by
  have c := Set.Ioo_subset_Icc_self hp
  by_cases h : p ≤ 1/2
  · rw [min_eq_left (by linarith : p ≤ 1-p)] at hd
    apply le_trans _ (o.moves_rate hp h hd)
    apply prob_mono _ _ c
    intro u _ e
    exact by_contra fun g => e (by rw [IsoGroup,ite_eq_left h,autSet_eq g])
  · rw [min_eq_right (by linarith : 1-p ≤ p)] at hd
    have g := o.moves_rate (flip_open hp) (by linarith) hd
    rw [← law_comp] at g
    apply le_trans _ g
    apply prob_mono _ _ c
    intro u _ e
    exact by_contra fun a => e (by rw [IsoGroup,ite_eq_right h,← autSet_comp net_loop,autSet_eq a])

theorem automorphism_group_window {r : ℕ → ℝ} (hp : Valid r) {x : ℝ}
    (h : Tendsto (autOffset d r) atTop (𝓝 x)) :
    Tendsto (fun n => law d n (r n) (IsoGroup (r n))) atTop (𝓝 1) := by
  have g := symRate_zero.const_mul 3
  rw [mul_zero] at g
  apply law_whp_of_failure
  apply squeeze_zero' (Eventually.of_forall fun n => (law_unit _ _ (hp.closed n) _).1) _ g
  filter_upwards [rate_order_eventual,auto_window_range h] with n o a
  exact o.aut_structure (hp n) a

lemma autSet_eq_one_of_asym {R : Network (Fin n)} (h : Asym R) :
    autSet R = {1} := by
  ext σ
  rw [mem_autSet,mem_singleton]
  constructor
  · intro g
    apply Equiv.ext
    intro i
    exact congrFun (h σ g) i
  · rintro rfl
    exact ⟨(1 : Equiv.Perm (Fin n)).bijective,fun _ _ => Iff.rfl⟩

lemma asym_isoPerm {R : Network (Fin n)} (h : Asym R) : autSet R = isoPerm R := by
  apply autSet_eq
  rintro ⟨f,a,x,_,e⟩
  exact e (congrFun (h f a) x)

end RT
