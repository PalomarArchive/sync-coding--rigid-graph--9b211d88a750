module

public import RandomThresholds.SecondWindow

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma within_critical {D : ℕ → ℝ} {c : ℝ} (h : Tendsto (fun n => D n-K n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, 99/100*L n ≤ D n ∧ D n ≤ 24*L n := by
  have e := (h.div_atTop log_top).add K_ratio
  rw [zero_add] at e
  filter_upwards [rate_order_eventual,e.eventually (le_mem_nhds (by norm_num : (99:ℝ)/100 < 1)),
    e.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 24))] with n o a b
  change 99/100 ≤ (D n-K n)/L n+K n/L n at a
  change (D n-K n)/L n+K n/L n ≤ 24 at b
  rw [← add_div,sub_add_cancel,le_div_iff₀ o.pos] at a
  rw [← add_div,sub_add_cancel,div_le_iff₀ o.pos] at b
  exact ⟨a,b⟩

lemma proxy_transfer {D f r : ℕ → ℝ} {c δ : ℝ}
    (h : Tendsto (fun n => D n-K n) atTop (𝓝 c))
    (g : ∀ᶠ n in atTop, |f n-proxy n (D n) δ| ≤ r n)
    (e : Tendsto (fun n => L n*r n) atTop (𝓝 0)) :
    Tendsto (fun n => L n*(F (D n-K₂ n) - f n)) atTop (𝓝 ((c+δ)*slopeF c)) := by
  have a : Tendsto (fun n => L n*(f n-proxy n (D n) δ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ e
    filter_upwards [g,rate_order_eventual] with n hn o
    rw [abs_mul,abs_of_pos o.pos]
    exact mul_le_mul_of_nonneg_left hn o.pos.le
  have y := (proxy_limit δ h).sub a
  rw [sub_zero] at y
  apply y.congr'
  exact Eventually.of_forall fun n => by dsimp only; ring

theorem graph_second_order {p : ℕ → ℝ} (hp : Valid p) {c : ℝ}
    (h : Tendsto (fun n => n*p n-K n) atTop (𝓝 c)) :
    Tendsto (fun n => L n * (F (n*p n-K₂ n) - law false n (p n) Core))
      atTop (𝓝 ((c+1)*slopeF c)) ∧
    Tendsto (fun n => L n * (F (n*p n-K₂ n) - law false n (1-p n) Core))
      atTop (𝓝 (c*slopeF c)) := by
  have a := within_critical (D:=fun n => n*p n) h
  have b := proxy_transfer (D:=fun n => n*p n) (f:=fun n => law false n (p n) Core) (δ:=1)
    h (by
      filter_upwards [fine_graph,a] with n g v using (g _ (hp n) v.1 v.2).1) fineCost_scaled
  have d := proxy_transfer (D:=fun n => n*p n) (f:=fun n => law false n (1-p n) Core) (δ:=0)
    h (by
      filter_upwards [fine_graph,a] with n g v using (g _ (hp n) v.1 v.2).2) fineCost_scaled
  rw [add_zero] at d
  exact ⟨b,d⟩

theorem complement_core_gap {p : ℕ → ℝ} (hp : Valid p) {c : ℝ}
    (h : Tendsto (fun n => n*p n-K n) atTop (𝓝 c)) :
    Tendsto (fun n => L n * (law false n (1-p n) Core - law false n (p n) Core))
      atTop (𝓝 (slopeF c)) := by
  obtain ⟨a,b⟩ := graph_second_order hp h
  have e := a.sub b
  rw [show (c+1)*slopeF c-c*slopeF c = slopeF c by ring] at e
  exact e.congr' (Eventually.of_forall fun n => by dsimp only;ring)

end RT
