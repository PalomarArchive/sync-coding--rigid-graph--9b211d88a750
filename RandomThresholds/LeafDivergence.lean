module

public import RandomThresholds.LeafVariance

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

lemma count_chebyshev {E : Type*} (s : Finset E) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (X : Finset E → ℝ) {m C : ℝ} (hm : 0 < m) (h1 : avg s r X = m)
    (h2 : avg s r (fun u => X u ^ 2) ≤ m + m^2*C)
    (P : Finset E → Prop) (hs : ∀ u, P u → 2*X u ≤ m) :
    prob s r P ≤ 4 * (m⁻¹ + C - 1) := by
  have hv : avg s r (fun u => (X u - m)^2) ≤ m + m^2*C - m^2 := by
    have eq : avg s r (fun u => (X u - m)^2) =
        avg s r (fun u => X u ^ 2) - 2*m*avg s r X + avg s r (fun _ => m^2) := by
      unfold avg
      rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro u _
      ring
    rw [eq,h1,avg_const]
    linarith only [h2]
  have le : prob s r P * m^2 ≤ 4 * avg s r (fun u => (X u - m)^2) := by
    unfold prob avg
    rw [sum_mul,mul_sum]
    apply sum_le_sum
    intro u _
    rw [mul_assoc, mul_left_comm (4:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg s r hr u)
    by_cases h : P u
    · simp only [ind,h,ite_true,one_mul]
      have hl : m ≤ 2*(m-X u) := by linarith only [hs u h]
      nlinarith only [pow_le_pow_left₀ hm.le hl 2]
    · simp only [ind,h,ite_false,zero_mul]
      positivity
  apply le_of_mul_le_mul_right _ (pow_pos hm 2)
  apply le.trans
  apply le_trans (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 4))
  exact le_of_eq (by field_simp)

variable {p : ℕ → ℝ} {d : Bool}

theorem leaves_diverge (hp : Valid p) (hs : Tendsto (leafShift d p) atTop atBot)
    (he : Tendsto (fun n : ℕ => (n:ℝ)^2 * p n) atTop atTop) (k : ℕ) :
    Tendsto (fun n => prob (edges d n) (p n) (fun u => J d u ≤ k)) atTop (𝓝 0) := by
  have hm := leaf_mean_below hp hs he
  have h0 := (below_scale hp hs).1
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).sub h0).pow (b d)
  have hc : Tendsto (fun n => leafCorr d n (p n)) atTop (𝓝 1) := by
    have e := ((tendsto_const_nhds (x := (1:ℝ))).add
      (he.inv_tendsto_atTop.const_mul 4)).div hh (by simp)
    simp only [sub_zero,one_pow,mul_zero,add_zero,div_one] at e
    exact e
  have h := ((hm.inv_tendsto_atTop.add hc).sub (tendsto_const_nhds (x := (1:ℝ)))).const_mul 4
  norm_num at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  filter_upwards [hm.eventually (eventually_gt_atTop (2*(k:ℝ))),eventually_ge_atTop 3] with n e hn
  have pos : 0 < leafMean d n (p n) := lt_of_le_of_lt (by positivity : 0 ≤ 2*(k:ℝ)) e
  apply count_chebyshev _ (hp.closed n) _ pos (leaf_mean d n (p n)) (leaf_second d hn (hp n))
  intro u hu
  exact le_trans (by exact_mod_cast Nat.mul_le_mul_left 2 hu : 2*(J d u:ℝ) ≤ 2*(k:ℝ)) e.le

theorem no_leaf_below (hp : Valid p) (hs : Tendsto (leafShift d p) atTop atBot)
    (he : Tendsto (fun n : ℕ => (n:ℝ)^2 * p n) atTop atTop) :
    Tendsto (fun n => prob (edges d n) (p n) (fun u => J d u = 0)) atTop (𝓝 0) := by
  simpa using leaves_diverge hp hs he 0
end RT
