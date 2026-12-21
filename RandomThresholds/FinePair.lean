module

public import RandomThresholds.FineDegree

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

def proxy (n : ℕ) (D δ : ℝ) := exp (-((D+δ)*exp (-(D-L n))))

lemma exp_proxy_cost {m a P ε : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a)
    (h : |P - exp (-m)| ≤ ε) (g : |m-a| ≤ ε) : |P - exp (-a)| ≤ 2*ε := by
  have e : exp (-(min m a)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (le_min hm ha))
  have b := ((exp_negative_diff m a).trans
    (mul_le_of_le_one_right (abs_nonneg _) e)).trans g
  exact (abs_sub_le _ _ _).trans (by linarith only [b,h])

theorem RateRange.precise_pair (h : RateRange d n p) (o : RateOrder n)
    (hd : 99/100*L n ≤ trialMean d n p) :
    |prob (edges d n) p (twoPlus d) - proxy n (trialMean d n p) 1| ≤ 2*(1/L n^2) ∧
    |prob (edges d n) p (fun u => J d u = 0) - proxy n (trialMean d n p) 0| ≤ 2*(1/L n^2) := by
  have c := Set.Ioo_subset_Icc_self h.valid
  have a := h.star_precise o hd
  have m := h.mean_precise o hd
  have t : 0 < trialMean d n p := by linarith only [hd,o.pos]
  have g : 0 ≤ leafMean d n p := (mul_nonneg (div_nonneg t.le (by norm_num))
    (isoTarget_pos _ _ _).le).trans h.leaf_lower
  have v := leaf_tv d o.order2 c (fun k => k = 0)
  rw [poissonEvent_zero] at v
  have z := g.trans (h.mean_sandwich o).2.1
  unfold proxy
  rw [add_zero]
  exact ⟨exp_proxy_cost z (by positivity) ((twoPlus_error d o.order2 c).trans a) m.2,
    exp_proxy_cost g (by positivity) (v.trans a) m.1⟩

end RT
