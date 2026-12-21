module

public import RandomThresholds.Stars

@[expose] public section

noncomputable section
namespace RT
open Finset Real Filter Topology
open scoped Classical
variable {n : ℕ} {p : ℝ}

def countIso (d : Bool) (u : Finset (Edge n)) := ∑ a : Fin n, ind (Alone d a u)

lemma count_small {d : Bool} {u : Finset (Edge n)}
    (h : FewIsolates (net d u)) : countIso d u ≤ 1 := by
  by_cases e : ∃ a, Alone d a u
  · obtain ⟨a,ha⟩ := e
    have eq (c : Fin n) : Alone d c u ↔ c = a :=
      ⟨fun hc => h c a (alone_iso hc) (alone_iso ha),fun he => he.symm ▸ ha⟩
    simp [countIso,ind,eq]
  · push Not at e
    simp [countIso,ind,e]

lemma avg_sum {E I : Type*} (s : Finset E) (p : ℝ) (S : Finset I)
    (f : I → Finset E → ℝ) :
    avg s p (fun u => ∑ i ∈ S, f i u) = ∑ i ∈ S, avg s p (f i) := by
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm]

lemma first_moment (d : Bool) (n : ℕ) (p : ℝ) :
    avg (edges d n) p (countIso d) = meanIso d n p := by
  unfold countIso
  rw [avg_sum _ _ _ (fun i u => ind (Alone d i u))]
  change (∑ i : Fin n, prob (edges d n) p (Alone d i)) = _
  simp [prob_alone,meanIso]

lemma second_moment (d : Bool) (n : ℕ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    avg (edges d n) p (fun u => countIso d u ^ 2) ≤
    meanIso d n p + meanIso d n p ^ 2 / (1-p)^2 := by
  let f := fun a c (u : Finset (Edge n)) => ind (Alone d a u ∧ Alone d c u)
  have eq (u : Finset (Edge n)) : countIso d u ^ 2 = ∑ a, ∑ c, f a c u := by
    rw [sq,countIso,sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro c _
    by_cases ha : Alone d a u <;> simp [f,ind,ha]
  simp_rw [eq]
  rw [avg_sum _ _ _ (fun a u => ∑ c, f a c u)]
  calc
    _ ≤ ∑ a : Fin n, ∑ c : Fin n, ((if a = c then isoProb d n p else 0) +
        isoProb d n p ^ 2 / (1-p)^2) := by
      apply sum_le_sum
      intro a _
      rw [avg_sum _ _ _ (f a)]
      exact sum_le_sum (fun c _ => prob_both d hp a c)
    _ = _ := by simp [sum_add_distrib,meanIso]; ring

lemma variance (d : Bool) (n : ℕ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    avg (edges d n) p (fun u => (countIso d u - meanIso d n p)^2) ≤
    meanIso d n p + meanIso d n p ^ 2 / (1-p)^2 - meanIso d n p ^ 2 := by
  let m := meanIso d n p
  have eq : avg (edges d n) p (fun u => (countIso d u - m)^2) =
      avg (edges d n) p (fun u => countIso d u ^ 2) -
      2*m*avg (edges d n) p (countIso d) + avg (edges d n) p (fun _ => m^2) := by
    unfold avg
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    ring
  rw [eq,first_moment,avg_const]
  unfold m
  linarith only [second_moment d n hp]

lemma small_count_bound (d : Bool) (hp : p ∈ Set.Ioo (0:ℝ) 1) (P : Network (Fin n) → Prop)
    (hm : 0 < meanIso d n p)
    (hs : ∀ u, P (net d u) → 2*countIso d u ≤ meanIso d n p) :
    law d n p P ≤ 4 * ((meanIso d n p)⁻¹ + ((1-p)^2)⁻¹ - 1) := by
  let m := meanIso d n p
  have pos : 0 < m := hm
  have le : law d n p P * m^2 ≤
      4 * avg (edges d n) p (fun u => (countIso d u - m)^2) := by
    unfold law prob avg
    rw [sum_mul,mul_sum]
    apply sum_le_sum
    intro u _
    have hw := weight_nonneg (edges d n) p ⟨hp.1.le,hp.2.le⟩ u
    rw [mul_assoc, mul_left_comm (4:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hw
    by_cases h : P (net d u)
    · simp only [ind,h,ite_true,one_mul]
      have hl : m ≤ 2*(m-countIso d u) := by linarith only [show 2*countIso d u ≤ m from hs u h]
      nlinarith only [pow_le_pow_left₀ pos.le hl 2]
    · simp only [ind,h,ite_false,zero_mul]
      positivity
  apply le_of_mul_le_mul_right _ (pow_pos pos 2)
  apply le.trans
  apply le_trans (mul_le_mul_of_nonneg_left (variance d n hp) (by norm_num : (0:ℝ) ≤ 4))
  change 4*(m + m^2/(1-p)^2 - m^2) ≤ 4*(m⁻¹ + ((1-p)^2)⁻¹ - 1)*m^2
  have hq := sub_pos.mpr hp.2
  field_simp
  exact le_of_eq (by ring)

theorem few_bound (d : Bool) (hp : p ∈ Set.Ioo (0:ℝ) 1) (hm : 2 ≤ meanIso d n p) :
    law d n p FewIsolates ≤ 4 * ((meanIso d n p)⁻¹ + ((1-p)^2)⁻¹ - 1) := by
  apply small_count_bound d hp _ (by linarith)
  intro u h
  linarith only [count_small h,hm]

theorem few_limit {p : ℕ → ℝ} (d : Bool) (hp : Valid p) (h0 : Tendsto p atTop (𝓝 0))
    (hm : Tendsto (fun n => meanIso d n (p n)) atTop atTop) :
    Tendsto (fun n => law d n (p n) FewIsolates) atTop (𝓝 0) := by
  have hh := (((tendsto_const_nhds (x := (1:ℝ))).sub h0).pow 2).inv₀ (by norm_num)
  have h := ((hm.inv_tendsto_atTop.add hh).sub (tendsto_const_nhds (x := (1:ℝ)))).const_mul 4
  norm_num at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  filter_upwards [hm.eventually (eventually_ge_atTop 2)] with n hn
  exact few_bound d (hp n) hn
end RT
