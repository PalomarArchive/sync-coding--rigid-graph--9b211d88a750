module

public import RandomThresholds.UnderTestRate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma RateOrder.rare_fold_rate (o : RateOrder n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hd : 99/100*L n ≤ 2*n*p) :
    prob (edges true n) p rareNoFold ≤ 4*symRate n := by
  have h := hp.1
  have a := o.hn
  have t : 0 < (n:ℝ)*p/2 := by linarith only [hd,o.pos]
  have v : n*p*exp (-(n*p/2)) ≤ 2 := by
    apply (mul_le_mul_of_nonneg_left (exp_neg_bound t) (by positivity)).trans
    rw [← mul_div_assoc,div_le_iff₀ t]
    linarith
  have w : n*exp (-5/2*n*p+6*p) ≤ symRate n := by
    nth_rw 1 [← exp_L (show 0 < n by have := o.size;omega)]
    rw [← exp_add,symRate,exp_le_exp]
    linarith only [hd,o.large,hp.2]
  apply (rare_noFold_bound o.order2 hp).trans
  apply (mul_le_mul_of_nonneg_left (pow_absent hp _) (by positivity)).trans
  calc
    _ = 2*(n*p*exp (-(n*p/2)))*(n*exp (-5/2*n*p+6*p)) := by
      push_cast [Nat.cast_sub o.order2]
      rw [show -p*(3*((n:ℝ)-2)) = -(n*p/2)+(-5/2*n*p+6*p) by ring,exp_add]
      ring
    _ ≤ 2*2*symRate n :=
      mul_le_mul (mul_le_mul_of_nonneg_left v (by norm_num)) w (by positivity) (by norm_num)
    _ = _ := by ring

theorem PowerOrder.sparse_fold_gap (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) : prob (edges true n) p (FoldGap true) ≤ 47*powerCost n := by
  have c := Set.Ioo_subset_Icc_self hp
  rw [fold_gap_eq]
  rcases le_total (trialMean true n p) (99/100*L n) with e|e
  · linarith only [o.noFold_low hp e,(law_unit true n c Core).1,power_sym n,power_pos n]
  have a := (abs_le.mp (o.power_pair hp e).1).2
  rw [trial_D] at a e
  have g : law true n p NoFold - prob (edges true n) p (twoPlus true) ≤ 4*symRate n :=
    (prob_cost _ c _ _).trans (o.rare_fold_rate c e)
  linarith only [g,a,(abs_le.mp (o.sparse_transfer hp h)).1,power_sym n]

theorem PowerOrder.sparse_fault (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) : law true n p coreFault ≤ 211*powerCost n := by
  have c := Set.Ioo_subset_Icc_self hp
  apply le_trans _ (((prob_or_le _ c _ _).trans
    (add_le_add (o.underlying_degree_gap hp h) (o.sparse_fold_gap hp h))).trans
    (le_of_eq (by ring)))
  apply prob_mono _ _ c
  rintro u _ (a|b)
  · exact Or.inl fun k => a ⟨fun t => ⟨k.mp t,noFold_noBad net_loop (core_noFold net_loop t)⟩,
      fun t => k.mpr t.1⟩
  · exact Or.inr b

theorem TestOrder.core_fault (o : TestOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (d : Bool) : law d n p coreFault ≤ 216*powerCost n := by
  cases d
  · exact o.graph_fault hp
  rcases le_total p (1/2) with h|h
  · exact (o.sparse_fault hp h).trans (by linarith only [power_pos n])
  · have v : (1732:ℝ)/n ≤ 27131/n := by gcongr; norm_num
    exact (o.dense_fault hp h).trans (v.trans
      (o.power_order.trans (by linarith only [power_pos n])))

end RT
