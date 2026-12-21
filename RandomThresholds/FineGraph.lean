module

public import RandomThresholds.FineBand
public import RandomThresholds.FinePair

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

def fineCost (n : ℕ) := 2*(1/L n^2)+bandError n

lemma fineCost_scaled : Tendsto (fun n => L n*fineCost n) atTop (𝓝 0) := by
  have g := (tendsto_const_nhds (x:=(2:ℝ)) |>.div_atTop log_top).add band_error_scaled
  rw [add_zero] at g
  apply g.congr'
  filter_upwards [rate_order_eventual] with n o
  change 2/L n + L n*bandError n = L n*fineCost n
  rw [fineCost]
  have a := o.pos
  field_simp

theorem fine_graph : ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1,
    99/100*L n ≤ n*p → n*p ≤ 24*L n →
    |law false n p Core - proxy n (n*p) 1| ≤ fineCost n ∧
    |law false n (1-p) Core - proxy n (n*p) 0| ≤ fineCost n := by
  filter_upwards [rate_order_eventual,band_retraction_precise] with n o a
  intro p hp h g
  have c := Set.Ioo_subset_Icc_self hp
  have r : RateRange false n p := ⟨o.size,o.large,hp,g⟩
  have v := r.precise_pair o (by rwa [trial_G])
  rw [trial_G,abs_le,abs_le] at v
  have b := a p c ⟨by linarith [o.pos],by linarith [o.big,o.pos]⟩
  have l : prob (edges false n) p (twoPlus false) - law false n p Core ≤ bandError n :=
    (prob_cost _ c _ _).trans b.1
  have u : law false n p Core ≤ prob (edges false n) p (twoPlus false) :=
    prob_mono _ _ c fun _ _ hc => graph_core_twoPlus o.order3 hc
  have f : prob (edges false n) p (fun u => J false u = 0) -
      law false n (1-p) Core ≤ bandError n := by
    rw [← law_comp]
    exact (prob_cost _ c _ _).trans b.2
  unfold fineCost
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [v.1.1,v.1.2,v.2.1,v.2.2,l,u,f,comp_leaf_bound n c]

end RT
