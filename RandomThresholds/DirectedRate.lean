module

public import RandomThresholds.DigraphCost

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma under_open (hp : p ∈ Set.Ioo (0:ℝ) 1) : 2*p-p^2 ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨by nlinarith [hp.1,hp.2],by nlinarith [sq_pos_of_pos (sub_pos.mpr hp.2)]⟩

lemma TableOrder.directed_sparse (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) : |law true n p Core - F (2*n*p-K n)| ≤ 41*slowRate n := by
  have c := Set.Ioo_subset_Icc_self hp
  have v := o.graph_direct (under_open hp)
    (by nlinarith [mul_nonneg (show 0 ≤ 1/2-p by linarith) (show 0 ≤ 3/2-p by linarith)])
  have r := o.slow_pos
  rw [abs_le]
  constructor
  · linarith only [(core_transfer n c).1,(abs_le.mp v).1,o.under_cost hp]
  rcases le_total (2*n*p) (99/100*L n) with a|a
  · have e := o.core_small (d:=true) hp (by rwa [trial_D])
    linarith only [e,(F_unit (2*n*p-K n)).1,r]
  · have e := (o.degree_pair (d:=true) hp (by rwa [trial_D])).1
    rw [trial_D,abs_le] at e
    have g : law true n p Core - prob (edges true n) p (twoPlus true) ≤ 4*symRate n :=
      (prob_cost _ c _ _).trans (o.rare_rate c a)
    linarith only [e.2,g,o.sym_le,r]

lemma RateOrder.dc_close (o : RateOrder n) {s : ℝ} (hs : 99/100*L n ≤ 2*s) :
    1 - Dcore s ≤ 2*slowRate n := by
  have a : exp (-s) ≤ symRate n := exp_le_exp.mpr (by linarith only [hs,o.pos])
  linarith only [dc_tail_exp (show 0 ≤ s by linarith [o.pos]),a,o.sym_le]

lemma RateOrder.half_order (o : RateOrder n) (h : 1/2 ≤ p) : 3*L n ≤ n*p := by
  have g := mul_le_mul_of_nonneg_left h o.hn.le
  linarith only [g,o.big,o.bulk,o.pos]

lemma product_gap {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ a - a*b ∧ a - a*b ≤ 1-b := by
  constructor
  · exact sub_nonneg.mpr (mul_le_of_le_one_right ha.1 hb.2)
  · linarith only [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)]

lemma dc_unit {t : ℝ} (h : 0 ≤ t) : Dcore t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,dc_le h⟩

theorem TableOrder.directed_rate (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law true n p Core - F (2*n*p-K n)*Dcore (n*(1-p))| ≤ 43*slowRate n := by
  have f := F_unit (2*n*p-K n)
  have g := dc_unit (mul_nonneg o.hn.le (sub_nonneg.mpr hp.2.le))
  have r := o.slow_pos
  rw [abs_le]
  rcases le_total p (1/2) with h|h
  · have a := abs_le.mp (o.directed_sparse hp h)
    have b := product_gap f g
    have e := o.dc_close (s:=n*(1-p)) (by
      linarith only [o.half_order (p:=1-p) (by linarith),o.pos])
    constructor <;> linarith only [a.1,a.2,b.1,b.2,e,r]
  · have a := abs_le.mp ((o.dense p ⟨h,hp.2.le⟩).trans o.fine)
    have b := product_gap g f
    have e := o.F_upper_tail (D:=2*n*p) (by linarith only [o.half_order h,o.pos])
    constructor <;> linarith only [a.1,a.2,b.1,b.2,e,r,o.inv_le]

end RT
