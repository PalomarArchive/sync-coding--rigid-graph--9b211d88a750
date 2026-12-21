module

public import RandomThresholds.InvariantWeight

@[expose] public section
noncomputable section
namespace RT
open Real Finset
open scoped Classical

variable {E : Type*} [DecidableEq E] {s : Finset E} {f : E → E} {p : ℝ}

omit [DecidableEq E] in
lemma stable_avg (f : E → E) (s : Finset E) (p : ℝ) (z : E → ℝ) :
    avg s p (fun t => ind (Stable f t) * ∏ i ∈ t, z i) =
      invWeight f s (1-p) (fun i => p * z i) := by
  unfold invWeight configs avg
  rw [sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases h : Stable f t <;> simp [h,ind,wt,prod_mul_distrib]
  ring

lemma exp_sq_upper (x : ℝ) : 1+2*x ≤ exp x ^ 2 := by
  rw [sq,← exp_add]
  linarith [add_one_le_exp (x+x)]

lemma mgf_stable (hs : Stable f s) (hp : p ∈ Set.Icc (0:ℝ) 1)
    {u : ℝ} (hu : 1 ≤ u) (small : (1-p)^2 + (p*u)^2 ≤ 1)
    (M : Finset E) (hM : M ⊆ s) :
    avg s p (fun t => ind (Stable f t) * u^(t ∩ M).card) ≤
      exp ((M.card : ℝ)*(-p+p^2*u^2) + ((M.filter fun e => f e = e).card:ℝ)*(p*u)) := by
  let z := fun i => if i ∈ M then u else 1
  let g := fun i => exp ((if i ∈ M then -p+p^2*u^2 else 0) +
      (if i ∈ M ∧ f i = i then p*u else 0))
  have nn : 0 ≤ u := by linarith
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp.2
  have zprod (t : Finset E) : (∏ i ∈ t, z i) = u^(t ∩ M).card := by
    have eq : t.filter (· ∈ M) = t ∩ M := by ext; simp
    unfold z
    rw [← prod_filter,eq,prod_const]
  simp_rw [← zprod]
  rw [stable_avg]
  have pp := hp.1
  have es : (1-p)^2 + (p*u)^2 ≤ 1+2*(-p+p^2*u^2) := by
    nlinarith only [mul_nonneg (sq_nonneg p) (sub_nonneg.mpr (one_le_pow₀ hu (n := 2)))]
  have ge : (∏ i ∈ s, g i) = exp ((M.card : ℝ)*(-p+p^2*u^2) +
      ((M.filter fun e => f e = e).card:ℝ)*(p*u)) := by
    have eq : s.filter (· ∈ M) = M := by ext i; simp; exact fun h => hM h
    have eq' : (s.filter fun i => i ∈ M ∧ f i = i) = M.filter (fun i => f i = i) := by
      ext i; simp; grind
    unfold g
    rw [← Real.exp_sum,sum_add_distrib,← sum_filter,← sum_filter,eq,eq']
    simp; ring
  rw [← ge]
  apply invWeight_le hs hq (mul_nonneg pp nn)
  · intro i _
    unfold z
    split
    · exact ⟨mul_nonneg pp nn,le_rfl⟩
    · exact ⟨by simpa, mul_le_mul_of_nonneg_left hu pp⟩
  · intro i hi
    refine ⟨(exp_pos _).le,?_,?_⟩
    · unfold g
      by_cases h : i ∈ M
      · apply le_trans _ (exp_sq_upper _)
        simp only [h,ite_true,true_and]
        split <;> linarith only [es,mul_nonneg pp nn]
      · simpa [h] using small
    · intro he
      unfold g z
      by_cases h : i ∈ M
      · simp only [h,he,ite_true,and_self]
        linarith only [add_one_le_exp (-p+p^2*u^2+p*u),mul_nonneg (sq_nonneg p) (sq_nonneg u)]
      · simp [h]

theorem prob_stable (hs : Stable f s) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    prob s p (Stable f) ≤ exp (-p*(1-p)*(s.filter (fun i => f i ≠ i)).card) := by
  classical
  let g := fun i => if f i ≠ i then exp (-p*(1-p)) else 1
  have ge : (∏ i ∈ s, g i) = exp (-p*(1-p)*(s.filter (fun i => f i ≠ i)).card) := by
    unfold g
    rw [← prod_filter,prod_const,mul_comm (-p*(1-p)),exp_nat_mul]
  have eq : prob s p (Stable f) = invWeight f s (1-p) (fun _ => p) := by
    simpa [prob] using stable_avg f s p (fun _ => 1)
  rw [← ge,eq]
  have q := sub_nonneg.mpr hp.2
  apply invWeight_le hs q hp.1 (fun _ _ => ⟨hp.1,le_rfl⟩)
  intro i _
  unfold g
  split
  · rename_i ne
    exact ⟨(exp_pos _).le,by linarith only [exp_sq_upper (-p*(1-p))],fun h => (ne h).elim⟩
  · exact ⟨zero_le_one,by linarith only [mul_nonneg hp.1 q],by intro; linarith⟩
end RT
