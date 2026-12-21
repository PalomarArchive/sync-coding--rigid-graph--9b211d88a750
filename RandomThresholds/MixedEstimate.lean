module

public import RandomThresholds.MixedDependence

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma mixed_cost_bound (d : Bool) (hn : 2 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    n*(2*mixedCost d n p+2*(isoProb d n p)^2) ≤ 2*starCost d 1 n p := by
  have a := flag_bounds hn hp (d:=d) (P:=(· = 0)) (le_refl 1)
    (by intro j hj;omega) (fun i => prob_flag_zero d i p)
  have b₁ := flag_bounds hn hp (d:=d) (P:=(· = 1)) (le_refl 1)
    (fun _ h => h.le) (fun i => prob_flag_one d i p)
  have e := a.1.1
  have f := b₁.1.1
  have v := hp.1
  have w := e.trans a.2
  let m := extMass d 1 n p
  let x := n*(b d*p*m)
  let y := n*(b d*p*m^2)
  have g : mixedCost d n p ≤ y+y+m*(x+(m+x)) := by
    change y+y+isoProb d n p*(x+(oneMass (b d*(n-1)) p+x)) ≤ _
    have hx : 0 ≤ x := by unfold x m;positivity
    exact add_le_add le_rfl (mul_le_mul a.2
      (add_le_add le_rfl (add_le_add b₁.2 le_rfl)) (by positivity) w)
  have h := pow_le_pow_left₀ e a.2 2
  apply le_trans (b:=(n:ℝ)*(2*(y+y+m*(x+(m+x)))+2*m^2))
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact add_le_add (mul_le_mul_of_nonneg_left g (by norm_num))
      (mul_le_mul_of_nonneg_left h (by norm_num))
  · unfold x y m starCost
    exact le_of_eq (by field_simp;ring)

theorem isolate_leaf_decouple (d : Bool) (hn : 2 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (P : ℕ → ℕ → Prop) :
    |prob (edges d n) p (fun u => P (NumIsolates (net d u)) (J d u)) -
      avg (edges d n) p (fun u => poissonEvent (meanIso d n p) (fun k => P k (J d u)))| ≤
        2*starCost d 1 n p := by
  have a := flag_bounds hn hp (d:=d) (P:=(· = 0)) (le_refl 1)
    (by intro j hj;omega) (fun i => prob_flag_zero d i p)
  have g := marked_tv hp (mixed_dependence d hp) a.1 univ P
  simp only [card_univ,Fintype.card_fin,markedLaw,isolate_flag_count] at g
  exact g.trans (mixed_cost_bound d hn hp)

end RT
