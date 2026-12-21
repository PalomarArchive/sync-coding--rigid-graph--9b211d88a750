module

public import RandomThresholds.TableOrder

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma flip_open (hp : p ∈ Set.Ioo (0:ℝ) 1) : 1-p ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr hp.2,sub_lt_self _ hp.1⟩

lemma trial_G (n : ℕ) (p : ℝ) : trialMean false n p = n*p := by simp [trialMean,b]

lemma trial_D (n : ℕ) (p : ℝ) : trialMean true n p = 2*n*p := by simp [trialMean,b]

lemma TableOrder.graph_direct (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : p ≤ 3/4) :
    |law false n p Core - F (n*p-K n)| ≤ 40*slowRate n := by
  have c := Set.Ioo_subset_Icc_self hp
  have a := law_unit false n c Core
  have w := F_unit (n*p-K n)
  have l := o.pos
  have r := o.slow_pos
  rw [abs_le]
  rcases le_total (n*p) (99/100*L n) with v|v
  · have g := o.core_small (d:=false) hp (by rwa [trial_G])
    have e := o.F_small (D:=n*p) (by linarith)
    constructor <;> linarith only [g,e,a.1,w.1,o.scale,r]
  rcases le_total (n*p) (L n^4) with f|f
  · have hband : Band n p := ⟨by linarith,f⟩
    have e := (o.degree_pair (d:=false) hp (by rwa [trial_G])).1
    rw [trial_G,abs_le] at e
    have lower : prob (edges false n) p (twoPlus false) - law false n p Core ≤ 1/L n :=
      (prob_cost _ c _ _).trans (o.band p c hband).1
    have upper : law false n p Core ≤ prob (edges false n) p (twoPlus false) :=
      prob_mono _ _ c fun _ _ hc => graph_core_twoPlus o.order3 hc
    constructor <;> linarith only [lower,upper,e.1,e.2,r,o.scale]
  · have e := o.F_upper_tail (D:=n*p) (by linarith [o.big])
    have g := o.central p c (by
      rw [mul_min_of_nonneg _ _ o.hn.le]
      exact le_min f (o.bulk.trans (mul_le_mul_of_nonneg_left (by linarith) o.hn.le)))
    rw [show (4:ℝ)/n=4*(1/(n:ℝ)) by ring] at g
    constructor <;> linarith only [a.2,g,e,w.2,o.inv_le,r]

lemma TableOrder.graph_flip (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : p ≤ 1/2) :
    |law false n (1-p) Core - (F (n*p-K n) + (1-p)^(n.choose 2))| ≤ 64*slowRate n := by
  have c := Set.Ioo_subset_Icc_self hp
  have j := Set.Ioo_subset_Icc_self (flip_open hp)
  have a := law_unit false n j Core
  have w := F_unit (n*p-K n)
  have l := o.pos
  have r := o.slow_pos
  have ne := pow_nonneg j.1 (n.choose 2)
  have u := comp_leaf_bound n c
  rw [abs_le]
  rcases le_total (n*p) (99/100*L n) with v|v
  · have g := o.sparse_leaves hp (by rwa [trial_G])
    have e := o.F_small (D:=n*p) (by linarith)
    constructor <;> linarith only [g,e,graph_full_lower n j,u,w.1,o.scale,r]
  have small := (o.empty_tiny c v).trans o.inv_le
  rcases le_total (n*p) (L n^4) with f|f
  · have hband : Band n p := ⟨by linarith,f⟩
    have e := (o.degree_pair (d:=false) hp (by rwa [trial_G])).2
    rw [trial_G,abs_le] at e
    have lower : prob (edges false n) p (fun u => J false u = 0) -
        law false n (1-p) Core ≤ 1/L n := by
      rw [← law_comp]
      exact (prob_cost _ c _ _).trans (o.band p c hband).2
    constructor <;> linarith only [lower,u,e.1,e.2,r,o.scale,small,ne]
  · have e := o.F_upper_tail (D:=n*p) (by linarith [o.big])
    have g := o.central (1-p) j (by rwa [sub_sub_cancel,min_eq_right (by linarith : p ≤ 1-p)])
    rw [show (4:ℝ)/n=4*(1/(n:ℝ)) by ring] at g
    constructor <;> linarith only [a.2,g,e,w.2,o.inv_le,r,small,ne]

theorem TableOrder.graph_rate (o : TableOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |law false n p Core - (F (n*min p (1-p)-K n) + p^(n.choose 2))| ≤ 64*slowRate n := by
  rcases le_total p (1-p) with v|v
  · rw [min_eq_left v,abs_le]
    have e := abs_le.mp (o.graph_direct hp (by linarith))
    have g := o.empty_tiny (Set.Ioo_subset_Icc_self (flip_open hp))
      (show 99/100*L n ≤ n*(1-p) from
        le_trans (by linarith [o.big,o.bulk,o.pos] : 99/100*L n ≤ (n:ℝ)*(1/4))
          (mul_le_mul_of_nonneg_left (by linarith) o.hn.le))
    rw [sub_sub_cancel] at g
    constructor <;> linarith only [g,e.1,e.2,o.inv_le,o.slow_pos,pow_nonneg hp.1.le (n.choose 2)]
  · rw [min_eq_right v]
    have e := o.graph_flip (flip_open hp) (by linarith)
    rwa [sub_sub_cancel] at e

end RT
