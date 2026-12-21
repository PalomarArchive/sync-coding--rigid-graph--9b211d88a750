module

public import RandomThresholds.UpperDegree
public import RandomThresholds.UniformDense
public import RandomThresholds.SymmetryRate
public import RandomThresholds.UniformTable

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

structure TableOrder (n : ℕ) : Prop extends RateOrder n where
  band : ∀ p ∈ Set.Icc (0:ℝ) 1, Band n p →
    prob (edges false n) p (fun u => twoPlus false u ∧ ¬Core (net false u)) ≤ 1/L n ∧
    prob (edges false n) p (fun u => J false u = 0 ∧ ¬Core (Comp (net false u))) ≤ 1/L n
  central : ∀ p ∈ Set.Icc (0:ℝ) 1, L n^4 ≤ n*min p (1-p) →
    1-4/(n:ℝ) ≤ law false n p Core
  dense : ∀ p ∈ Set.Icc (1/2:ℝ) 1,
    |law true n p Core - Dcore (n*(1-p))| ≤ 27131/(n:ℝ)

lemma table_order_eventual : ∀ᶠ n in atTop, TableOrder n := by
  filter_upwards [rate_order_eventual,band_retraction_rates,central_uniform_rate,dense_uniform_rate]
    with n h g a b
  exact ⟨h,g,a,b⟩

lemma RateOrder.order3 (o : RateOrder n) : 3 ≤ n := by have := o.size;omega
lemma RateOrder.order2 (o : RateOrder n) : 2 ≤ n := by have := o.size;omega

lemma RateOrder.sym_le (o : RateOrder n) : symRate n ≤ slowRate n := o.small.trans o.scale

lemma RateOrder.inv_le (o : RateOrder n) : 1/(n:ℝ) ≤ slowRate n := o.inv.trans o.sym_le

lemma RateOrder.fine (o : RateOrder n) : 27131/(n:ℝ) ≤ slowRate n := by
  have a : 27131/(n:ℝ) ≤ 1/L n := by
    rw [div_le_div_iff₀ o.hn o.pos,one_mul]
    have g := o.pow (by decide : 2 ≤ 8)
    have v := (mul_le_mul_of_nonneg_left o.inv (sq_nonneg (L n))).trans g
    rw [← mul_div_assoc,mul_one,div_le_iff₀ o.hn,one_mul] at v
    nlinarith [o.large]
  exact a.trans o.scale

lemma law_unit (d : Bool) (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) (A : Network (Fin n) → Prop) :
    law d n p A ∈ Set.Icc (0:ℝ) 1 := prob_bounds _ _ hp _

lemma prob_cost {E : Type*} (s : Finset E) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (A B : Finset E → Prop) : prob s p A - prob s p B ≤ prob s p (fun u => A u ∧ ¬B u) := by
  have g := prob_and_ge s p hp A (fun u => ¬ B u)
  rw [prob_not s p B] at g
  linarith

lemma RateOrder.core_small (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hd : trialMean d n p ≤ 99/100*L n) :
    law d n p Core ≤ 40*slowRate n := by
  have a : law d n p Core ≤ law d n p FewIsolates :=
    prob_mono _ _ (Set.Ioo_subset_Icc_self hp)
      (fun _ _ hc i _ hi _ => (core_no_iso o.order2 net_loop hc i hi).elim)
  linarith only [a,(o.low_range hp hd).few_below_rate hd,o.sym_le]

lemma comp_leaf_bound (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    law false n (1-p) Core ≤ prob (edges false n) p (fun u => J false u = 0) := by
  rw [← law_comp]
  apply prob_mono _ _ hp
  intro u hu hc
  change Core (Comp (net false u)) at hc
  rw [← net_comp] at hc
  have g := graph_core_complement hc
  rwa [Finset.sdiff_sdiff_eq_self hu] at g

lemma graph_full_lower (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    p^(n.choose 2) ≤ law false n p Core := by
  rw [← edges_G,← sub_nonneg,← full_mass]
  exact (prob_bounds _ _ hp _).1

end RT
