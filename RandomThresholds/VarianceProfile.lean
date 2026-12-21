module

public import RandomThresholds.PowerAccuracy

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

def completeCurve (s : ℝ) := exp (-(s/2))*(1-exp (-(s/2)))
def fullScale (n : ℕ) (p : ℝ) := (n:ℝ)^2*(1-p)

lemma complete_curve_gap (hn : 3 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |completeVariance n p - completeCurve (fullScale n p)| ≤ 10/(n:ℝ) := by
  have a : p^(n.choose 2) ∈ Set.Icc (0:ℝ) 1 := ⟨pow_nonneg hp.1 _,pow_le_one₀ hp.1 hp.2⟩
  have b : exp (-(fullScale n p/2)) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (by
      have := sub_nonneg.mpr hp.2
      unfold fullScale
      positivity))⟩
  have e : |1 - p^(n.choose 2) - exp (-(fullScale n p/2))| ≤ 1 :=
    abs_le.mpr ⟨by linarith [a.2,b.2],by linarith [a.1,b.1]⟩
  rw [completeVariance,completeCurve,show ∀ x y : ℝ, x*(1-x)-y*(1-y) =
    (x-y)*(1-x-y) by intros;ring,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) e).trans (complete_power_accuracy hn hp)

lemma RateOrder.complete_curve (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |completeVariance n p - completeCurve (fullScale n p)| ≤ powerCost n := by
  apply (complete_curve_gap o.order3 (Set.Ioo_subset_Icc_self hp)).trans
  apply le_trans _ o.power_order
  gcongr
  norm_num

theorem PowerOrder.distance_separation (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |orderDistance false n p - completeCurve (fullScale n p) - asymCoreCov false n p|
      ≤ 507*powerCost n := by
  have a := abs_le.mp (o.graph_distance hp)
  have b := o.covariance hp false
  rw [trial_G,abs_le] at b
  have c := abs_le.mp (o.complete_curve hp)
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]

end RT
