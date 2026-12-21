module

public import RandomThresholds.MarkedLaw

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {E I : Type*} {s : Finset E} {S : Finset I} {δ r : ℝ}
  {A : I → Finset E → Prop} {Y : Finset E → ℕ}

lemma marked_cut (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : MarkedDependence s p A Y δ r) (hd : δ ∈ Set.Icc (0:ℝ) 1)
    (S : Finset I) (m : ℕ) (hm : S.card < m) (P : ℕ → ℕ → Prop) :
    |markedLaw s p A Y S P -
      avg s p (fun u => poissonCut m (fun k => P k (Y u)) (S.card*δ))| ≤ S.card*(2*r+2*δ^2) := by
  induction S using Finset.induction_on generalizing m P with
  | empty =>
    simp only [card_empty,Nat.cast_zero,zero_mul,poissonCut_zero hm]
    simp [markedLaw,prob,indicatorCount]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at hm ⊢
    have a := ih m (by omega) P
    have b := ih (m-1) (by omega) (fun k => P (k+1))
    have g := avg_distance (s:=s) hp
      (f:=fun u => poissonCut m (fun k => P k (Y u)) (S.card*δ+δ))
      (g:=fun u => (1-δ)*poissonCut m (fun k => P k (Y u)) (S.card*δ) +
        δ*poissonCut (m-1) (fun k => P (k+1) (Y u)) (S.card*δ))
      (fun u => poissonCut_step m (fun k => P k (Y u)) (mul_nonneg (Nat.cast_nonneg S.card) hd.1) hd.1)
    rw [avg_mixture] at g
    have e := bernoulli_mixture_error hd a b (marked_recurrence h hi P) g
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact e.trans_eq (by ring)

lemma avg_poisson_limit {a : ℝ} (ha : 0 ≤ a) (s : Finset E) (p : ℝ)
    (P : Finset E → ℕ → Prop) :
    Tendsto (fun m => avg s p (fun u => poissonCut m (P u) a)) atTop
      (𝓝 (avg s p (fun u => poissonEvent a (P u)))) := by
  unfold avg
  exact tendsto_finsetSum _ fun u _ => (poissonCut_limit ha (P u)).const_mul _

theorem marked_tv (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : MarkedDependence s p A Y δ r) (hd : δ ∈ Set.Icc (0:ℝ) 1)
    (S : Finset I) (P : ℕ → ℕ → Prop) :
    |markedLaw s p A Y S P -
      avg s p (fun u => poissonEvent (S.card*δ) (fun k => P k (Y u)))| ≤ S.card*(2*r+2*δ^2) := by
  have ha := mul_nonneg (Nat.cast_nonneg S.card) hd.1
  apply le_of_tendsto ((tendsto_const_nhds (x:=markedLaw s p A Y S P)).sub
    (avg_poisson_limit ha s p (fun u k => P k (Y u)))).abs
  filter_upwards [eventually_gt_atTop S.card] with m hm
  exact marked_cut hp h hd S m hm P

end RT
