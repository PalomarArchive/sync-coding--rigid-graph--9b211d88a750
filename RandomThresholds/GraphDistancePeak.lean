module

public import RandomThresholds.GraphOrderLimit

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {r : ℕ → ℝ} {s : ℝ}

theorem graph_distance_window (hp : Valid r)
    (h : Tendsto (fun n : ℕ => (n:ℝ)^2*(1-r n)) atTop (𝓝 s)) :
    Tendsto (fun n => orderDistance false n (r n)) atTop (𝓝 (exp (-(s/2))*(1-exp (-(s/2))))) := by
  apply (graph_distance_law hp).limit.mpr
  have c : Continuous completeCurve := by unfold completeCurve;fun_prop
  exact (c.tendsto s).comp h

theorem graph_distance_far (hp : Valid r)
    (h : Tendsto (fun n : ℕ => (n:ℝ)^2*(1-r n)) atTop atTop) :
    Tendsto (fun n => orderDistance false n (r n)) atTop (𝓝 0) := by
  apply (graph_distance_law hp).limit.mpr
  have v := tendsto_exp_neg_atTop_nhds_zero.comp (h.atTop_div_const (by norm_num : (0:ℝ) < 2))
  have e := v.mul (tendsto_const_nhds (x:=(1:ℝ)) |>.sub v)
  rw [zero_mul] at e
  exact e

def dependenceParam (n : ℕ) := endpointRate (2*log 2) (n^2)

lemma dependence_valid : Valid dependenceParam := fun n => endpoint_valid _ (n^2)

theorem graph_order_peak_attained :
    Tendsto (fun n => orderDistance false n (dependenceParam n)) atTop (𝓝 (1/4)) := by
  apply (graph_order_peak_iff dependence_valid).mpr
  apply tendsto_const_nhds.congr'
  have h : Tendsto (fun n : ℕ => n^2) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_self_pow (by decide : 2 ≠ 0) n) tendsto_id
  have a : 0 < 2*log 2 := mul_pos (by norm_num) (log_pos (by norm_num))
  filter_upwards [h.eventually (endpoint_eventual a)] with n v
  have e := v.2.1
  unfold t at e
  rw [Nat.cast_pow] at e
  exact e.symm

theorem sharp_graph_dependence {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, (∀ p ∈ Set.Icc (0:ℝ) 1, orderDistance false n p ≤ 1/4) ∧
      1/4-ε < orderDistance false n (dependenceParam n) := by
  filter_upwards [graph_order_peak_attained.eventually (lt_mem_nhds (sub_lt_self _ he))]
    with n v
  exact ⟨fun _ => orderDistance_quarter false n,v⟩

end RT
