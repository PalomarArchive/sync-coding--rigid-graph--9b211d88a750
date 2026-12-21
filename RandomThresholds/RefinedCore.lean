module

public import RandomThresholds.RefinedDegree

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma TableOrder.graph_direct₂ (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : p ≤ 3/4) :
    |law false n p Core - F (n*p-K₂ n)| ≤ 40*(1/L n) := by
  have c := Set.Ioo_subset_Icc_self hp
  have a := law_unit false n c Core
  have w := F_unit (n*p-K₂ n)
  have l := o.pos
  have r := o.residual_pos
  rw [abs_le]
  rcases le_total (n*p) (99/100*L n) with v|v
  · have g := o.core_small₂ (d:=false) hp (by rwa [trial_G])
    have e := o.F₂_small (D:=n*p) (by linarith)
    constructor <;> linarith only [g,e,a.1,w.1,r]
  rcases le_total (n*p) (L n^4) with f|f
  · have hband : Band n p := ⟨by linarith,f⟩
    have e := (o.degree_pair₂ (d:=false) hp (by rwa [trial_G])).1
    rw [trial_G,abs_le] at e
    have lower : prob (edges false n) p (twoPlus false) - law false n p Core ≤ 1/L n :=
      (prob_cost _ c _ _).trans (o.band p c hband).1
    have upper : law false n p Core ≤ prob (edges false n) p (twoPlus false) :=
      prob_mono _ _ c fun _ _ hc => graph_core_twoPlus o.order3 hc
    constructor <;> linarith only [lower,upper,e.1,e.2,r]
  · have e := o.F₂_tail (D:=n*p) (by linarith [o.big])
    have g := o.central p c (by
      rw [mul_min_of_nonneg _ _ o.hn.le]
      exact le_min f (o.bulk.trans (mul_le_mul_of_nonneg_left (by linarith) o.hn.le)))
    rw [show (4:ℝ)/n=4*(1/(n:ℝ)) by ring] at g
    constructor <;> linarith only [a.2,g,e,w.2,o.residual_inv,r]

lemma TableOrder.graph_flip₂ (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : p ≤ 1/2) :
    |law false n (1-p) Core - (F (n*p-K₂ n) + (1-p)^(n.choose 2))| ≤ 64*(1/L n) := by
  have c := Set.Ioo_subset_Icc_self hp
  have j := Set.Ioo_subset_Icc_self (flip_open hp)
  have a := law_unit false n j Core
  have w := F_unit (n*p-K₂ n)
  have l := o.pos
  have r := o.residual_pos
  have ne := pow_nonneg j.1 (n.choose 2)
  have u := comp_leaf_bound n c
  rw [abs_le]
  rcases le_total (n*p) (99/100*L n) with v|v
  · have g := o.sparse_leaves₂ hp (by rwa [trial_G])
    have e := o.F₂_small (D:=n*p) (by linarith)
    constructor <;> linarith only [g,e,graph_full_lower n j,u,w.1,r]
  have small := (o.empty_tiny c v).trans o.residual_inv
  rcases le_total (n*p) (L n^4) with f|f
  · have hband : Band n p := ⟨by linarith,f⟩
    have e := (o.degree_pair₂ (d:=false) hp (by rwa [trial_G])).2
    rw [trial_G,abs_le] at e
    have lower : prob (edges false n) p (fun u => J false u = 0) -
        law false n (1-p) Core ≤ 1/L n := by
      rw [← law_comp]
      exact (prob_cost _ c _ _).trans (o.band p c hband).2
    constructor <;> linarith only [lower,u,e.1,e.2,r,small,ne]
  · have e := o.F₂_tail (D:=n*p) (by linarith [o.big])
    have g := o.central (1-p) j (by rwa [sub_sub_cancel,min_eq_right (by linarith : p ≤ 1-p)])
    rw [show (4:ℝ)/n=4*(1/(n:ℝ)) by ring] at g
    constructor <;> linarith only [a.2,g,e,w.2,o.residual_inv,r,small,ne]

theorem TableOrder.graph_rate₂ (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law false n p Core - (F (n*min p (1-p)-K₂ n) + p^(n.choose 2))| ≤ 64*(1/L n) := by
  rcases le_total p (1-p) with v|v
  · rw [min_eq_left v,abs_le]
    have e := abs_le.mp (o.graph_direct₂ hp (by linarith))
    have g := o.empty_tiny (Set.Ioo_subset_Icc_self (flip_open hp))
      (show 99/100*L n ≤ n*(1-p) from
        le_trans (by linarith [o.big,o.bulk,o.pos] : 99/100*L n ≤ (n:ℝ)*(1/4))
          (mul_le_mul_of_nonneg_left (by linarith) o.hn.le))
    rw [sub_sub_cancel] at g
    constructor <;> linarith only [g,e.1,e.2,o.residual_inv,o.residual_pos,pow_nonneg hp.1.le (n.choose 2)]
  · rw [min_eq_right v]
    have e := o.graph_flip₂ (flip_open hp) (by linarith)
    rwa [sub_sub_cancel] at e

lemma RateOrder.under_cost₂ (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    F (2*n*p-K₂ n) - F (n*(2*p-p^2)-K₂ n) ≤ (1/L n) := by
  have a := hp.1
  have b := hp.2
  have c := o.hn
  rcases le_total (n*p) (24*L n) with g|g
  · have h : RateRange false n p := ⟨o.size,o.large,hp,g⟩
    have e := (h.budget.2.2.trans (sym_rate_four o.large)).trans o.small
    rw [trial_G] at e
    apply (F_lipschitz_up (by linarith only [mul_nonneg c.le (sq_nonneg p)])).trans
    linarith only [e]
  · have e := mul_le_mul_of_nonneg_left (show p ≤ 2*p-p^2 by nlinarith) c.le
    have y := o.F₂_tail (D:=n*(2*p-p^2)) (by linarith only [g,e,o.pos])
    linarith only [y,o.residual_inv,(F_unit (2*n*p-K₂ n)).2]

lemma TableOrder.directed_sparse₂ (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) : |law true n p Core - F (2*n*p-K₂ n)| ≤ 41*(1/L n) := by
  have c := Set.Ioo_subset_Icc_self hp
  have v := o.graph_direct₂ (under_open hp)
    (by nlinarith [mul_nonneg (show 0 ≤ 1/2-p by linarith) (show 0 ≤ 3/2-p by linarith)])
  have r := o.residual_pos
  rw [abs_le]
  constructor
  · linarith only [(core_transfer n c).1,(abs_le.mp v).1,o.under_cost₂ hp]
  rcases le_total (2*n*p) (99/100*L n) with a|a
  · have e := o.core_small₂ (d:=true) hp (by rwa [trial_D])
    linarith only [e,(F_unit (2*n*p-K₂ n)).1,r]
  · have e := (o.degree_pair₂ (d:=true) hp (by rwa [trial_D])).1
    rw [trial_D,abs_le] at e
    have g : law true n p Core - prob (edges true n) p (twoPlus true) ≤ 4*symRate n :=
      (prob_cost _ c _ _).trans (o.rare_rate c a)
    linarith only [e.2,g,o.small,r]

lemma RateOrder.dc_close₂ (o : RateOrder n) {s : ℝ} (hs : 99/100*L n ≤ 2*s) :
    1 - Dcore s ≤ 2*(1/L n) := by
  have a : exp (-s) ≤ symRate n := exp_le_exp.mpr (by linarith only [hs,o.pos])
  linarith only [dc_tail_exp (show 0 ≤ s by linarith [o.pos]),a,o.small]

theorem TableOrder.directed_rate₂ (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law true n p Core - F (2*n*p-K₂ n)*Dcore (n*(1-p))| ≤ 43*(1/L n) := by
  have f := F_unit (2*n*p-K₂ n)
  have g := dc_unit (mul_nonneg o.hn.le (sub_nonneg.mpr hp.2.le))
  have r := o.residual_pos
  rw [abs_le]
  rcases le_total p (1/2) with h|h
  · have a := abs_le.mp (o.directed_sparse₂ hp h)
    have b := product_gap f g
    have e := o.dc_close₂ (s:=n*(1-p)) (by
      linarith only [o.half_order (p:=1-p) (by linarith),o.pos])
    constructor <;> linarith only [a.1,a.2,b.1,b.2,e,r]
  · have a := abs_le.mp ((o.dense p ⟨h,hp.2.le⟩).trans o.residual_fine)
    have b := product_gap g f
    have e := o.F₂_tail (D:=2*n*p) (by linarith only [o.half_order h,o.pos])
    constructor <;> linarith only [a.1,a.2,b.1,b.2,e,r,o.residual_inv]

end RT
