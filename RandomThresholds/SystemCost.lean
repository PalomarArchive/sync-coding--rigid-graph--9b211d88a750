module

public import RandomThresholds.RankSpectrum

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {R : Network (Fin n)} {f : Fin n → Fin n} {u : Finset (Edge n)}
variable {x y z w : Fin n} {i j : Edge n} {S : Finset (Edge n)}

def systemCost (n : ℕ) (p : ℝ) :=
  (4*(n:ℝ)^3*(1-p)^4+2*(n:ℝ)^4*(1-p)^5)*guardFactor n (1-p)

theorem system_cost_bound (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    law true n p (fun R => ¬RetractionSystem R) ≤ systemCost n p := by
  apply le_trans _ (((prob_or_le _ hp _ _).trans (add_le_add (guarded_fault_bound hn hp)
    (triple_fault_bound hn hp sharedSource))).trans (le_of_eq (by unfold systemCost; ring)))
  apply prob_mono _ _ hp
  intro v _ a
  exact or_iff_not_imp_left.mpr fun b => by_contra fun c => a (guarded_system b c)

theorem system_price (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    systemCost n p ≤ 4/3*((1730+secondaryCost (n*(1-p))/n)/n) := by
  have hq := sub_nonneg.mpr hp.2
  have hs := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hq
  have g : 0 ≤ guardFactor n (1-p) := by unfold guardFactor; positivity
  have e : (3*(n:ℝ)^3*(1-p)^4+2*(n:ℝ)^4*(1-p)^5)*guardFactor n (1-p) ≤
      (1730+secondaryCost (n*(1-p))/n)/n := by
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (add_le_add (primary_bound hs) (le_refl _))
    exact le_of_eq (by unfold guardFactor secondaryCost;field_simp;ring)
  unfold systemCost
  linarith only [e,mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4)
    (pow_nonneg hq 5)) g]

theorem LargeSize.systems (o : LargeSize n) (hp : p ∈ Set.Icc (1/2:ℝ) 1) :
    law true n p (fun R => ¬RetractionSystem R) ≤ 2308/(n:ℝ) := by
  have h : 8 ≤ n := by have := o.size;omega
  have c : p ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hp.1],hp.2⟩
  rcases le_total (n*(1-p)) (L n^4) with a|a
  · have g := secondary_bound (by linarith [o.high] : 1 ≤ L n)
      (mul_nonneg o.rate.hn.le (sub_nonneg.mpr hp.2)) a
    have v := (div_le_div_of_nonneg_right g o.rate.hn.le).trans o.secondary
    apply ((system_cost_bound h c).trans (system_price h c)).trans
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add le_rfl v)
      o.rate.hn.le) (by norm_num : (0:ℝ) ≤ 4/3)).trans_eq (by ring)
  · have g := o.rate.mutual_bound p hp a
    have b : law true n p (fun R => ¬RetractionSystem R) ≤
        law true n p (fun R => ¬Core R) :=
      prob_mono _ _ c fun _ _ e v => e (v.system net_loop)
    apply b.trans
    unfold law at g ⊢
    rw [prob_not]
    linarith only [g,show (4:ℝ)/n ≤ 2308/n by gcongr;norm_num]

end RT
