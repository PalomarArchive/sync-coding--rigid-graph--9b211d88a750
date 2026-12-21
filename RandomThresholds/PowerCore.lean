module

public import RandomThresholds.PowerOrder

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma PowerOrder.direct_core (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 3/4) :
    |law false n p Core - transition n (n*p) 1| ≤ 40*powerCost n := by
  have c := Set.Ioo_subset_Icc_self hp
  have a := law_unit false n c Core
  have w := o.transition_unit (n*p) zero_le_one
  have l := o.pos
  have r := power_pos n
  rw [abs_le]
  by_cases v : n*p < 99/100*L n
  · have g := o.core_small_rate (d:=false) hp (by rw [trial_G]; exact v.le)
    rw [transition,ite_eq_left v]
    constructor <;> linarith only [g,a.1,power_sym n,r]
  push Not at v
  rcases le_total (n*p) (L n^4) with f|f
  · have hband : Band n p := ⟨by linarith,f⟩
    have e := (o.power_pair (d:=false) hp (by rwa [trial_G])).1
    rw [trial_G,abs_le] at e
    have lower : prob (edges false n) p (twoPlus false) - law false n p Core ≤ bandPower n :=
      (prob_cost _ c _ _).trans (o.sharpBand p c hband).1
    have upper : law false n p Core ≤ prob (edges false n) p (twoPlus false) :=
      prob_mono _ _ c fun _ _ hc => graph_core_twoPlus o.order3 hc
    constructor <;> linarith only [lower,upper,e.1,e.2,r,power_sym n,power_band n]
  · have e := o.late_transition (D:=n*p) (by linarith [o.big]) (δ:=1) le_rfl
    have g := o.central p c (by
      rw [mul_min_of_nonneg _ _ o.hn.le]
      exact le_min f (o.bulk.trans (mul_le_mul_of_nonneg_left (by linarith) o.hn.le)))
    rw [show (4:ℝ)/n=4*(1/(n:ℝ)) by ring] at g
    constructor <;> linarith only [a.2,g,e,w.2,o.power_inv,r]

lemma PowerOrder.complement_core (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) :
    |law false n (1-p) Core - (transition n (n*p) 0 + (1-p)^(n.choose 2))| ≤
      88*powerCost n := by
  have c := Set.Ioo_subset_Icc_self hp
  have j := Set.Ioo_subset_Icc_self (flip_open hp)
  have a := law_unit false n j Core
  have w := o.transition_unit (n*p) (δ:=0) le_rfl
  have l := o.pos
  have r := power_pos n
  have ne := pow_nonneg j.1 (n.choose 2)
  have u := comp_leaf_bound n c
  rw [abs_le]
  by_cases v : n*p < 99/100*L n
  · have g := o.sparse_leaves_rate hp (by rw [trial_G]; exact v.le)
    rw [transition,ite_eq_left v]
    constructor <;> linarith only [g,graph_full_lower n j,u,power_sym n,r]
  push Not at v
  have small := (o.empty_tiny c v).trans o.power_inv
  rcases le_total (n*p) (L n^4) with f|f
  · have hband : Band n p := ⟨by linarith,f⟩
    have e := (o.power_pair (d:=false) hp (by rwa [trial_G])).2
    rw [trial_G,abs_le] at e
    have lower : prob (edges false n) p (fun u => J false u = 0) -
        law false n (1-p) Core ≤ bandPower n := by
      rw [← law_comp]
      exact (prob_cost _ c _ _).trans (o.sharpBand p c hband).2
    constructor <;> linarith only [lower,u,e.1,e.2,r,power_band n,power_sym n,small,ne]
  · have e := o.late_transition (D:=n*p) (by linarith [o.big]) (δ:=0) zero_le_one
    have g := o.central (1-p) j (by rwa [sub_sub_cancel,min_eq_right (by linarith : p ≤ 1-p)])
    rw [show (4:ℝ)/n=4*(1/(n:ℝ)) by ring] at g
    constructor <;> linarith only [a.2,g,e,w.2,o.power_inv,r,small,ne]

theorem PowerOrder.graph_transition (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law false n p Core - (transition n (n*min p (1-p)) (graphShift p) + p^(n.choose 2))| ≤
      88*powerCost n := by
  rw [graphShift]
  split
  · rename_i h
    rw [min_eq_left (by linarith : p ≤ 1-p),abs_le]
    have e := abs_le.mp (o.direct_core hp (by linarith))
    have g := o.empty_tiny (Set.Ioo_subset_Icc_self (flip_open hp))
      (by linarith only [o.half_order (p:=1-p) (by linarith),o.pos])
    rw [sub_sub_cancel] at g
    constructor <;> linarith only [g,e.1,e.2,o.power_inv,power_pos n,pow_nonneg hp.1.le (n.choose 2)]
  · rename_i h
    rw [min_eq_right (by linarith : 1-p ≤ p)]
    have e := o.complement_core (flip_open hp) (by linarith)
    rwa [sub_sub_cancel] at e

theorem PowerOrder.sparse_transfer (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) :
    |law true n p Core - transition n (2*n*p) 1| ≤ 42*powerCost n := by
  have c := Set.Ioo_subset_Icc_self hp
  have v := o.direct_core (under_open hp)
    (by nlinarith [mul_nonneg (show 0 ≤ 1/2-p by linarith) (show 0 ≤ 3/2-p by linarith)])
  have r := power_pos n
  rw [abs_le]
  constructor
  · linarith only [(core_transfer n c).1,(abs_le.mp v).1,o.under_transition hp,power_sym n]
  rcases le_total (2*n*p) (99/100*L n) with a|a
  · have e := o.core_small_rate (d:=true) hp (by rwa [trial_D])
    linarith only [e,(o.transition_unit (2*n*p) zero_le_one).1,r,power_sym n]
  · have e := (o.power_pair (d:=true) hp (by rwa [trial_D])).1
    rw [trial_D,abs_le] at e
    have g : law true n p Core - prob (edges true n) p (twoPlus true) ≤ 4*symRate n :=
      (prob_cost _ c _ _).trans (o.rare_rate c a)
    linarith only [e.2,g,power_sym n,r]

end RT
