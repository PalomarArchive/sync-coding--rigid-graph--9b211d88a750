module

public import RandomThresholds.Moments
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-! Binomial moments and point probabilities. All expectations below are finite sums. -/
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

def poissonMass (a : ℝ) (r : ℕ) := exp (-a) * (a^r / r.factorial)

/-- Partial sieve for the event of exactly r successes, ending at index m. -/
def sieve (r m : ℕ) (f : ℕ → ℝ) :=
  ∑ j ∈ range (m+1), (-1:ℝ)^j * ((j+r).choose r : ℝ) * f (j+r)

lemma sieve_point (r m v : ℕ) :
    sieve r m (fun k => v.choose k) =
      ind (v = r) + (-1:ℝ)^m * (if v > r then (v.choose r : ℝ) * ((v-r-1).choose m) else 0) := by
  have eq : sieve r m (fun k => v.choose k) =
      (v.choose r : ℝ) * ∑ j ∈ range (m+1), (-1:ℝ)^j * ((v-r).choose j : ℝ) := by
    rw [sieve,mul_sum]
    apply sum_congr rfl
    intro j _
    have h := Nat.choose_mul (n := v) (s := r) (k := j+r) (by omega)
    rw [Nat.add_sub_cancel] at h
    have g := congrArg (Nat.cast : ℕ → ℝ) h
    simp only [Nat.cast_mul] at g
    linarith only [congrArg (fun z => (-1:ℝ)^j * z) g]
  rw [eq]
  rcases lt_trichotomy v r with h|h|h
  · simp [Nat.choose_eq_zero_of_lt h,ind,h.ne,h.not_gt]
  · subst v
    rw [Nat.sub_self,sum_eq_single_of_mem 0 (by simp)]
    · simp [ind]
    intro j _ hj
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
  · have e : ∑ j ∈ range (m+1), (-1:ℝ)^j * ((v-r).choose j : ℝ) =
        (-1:ℝ)^m * ((v-r-1).choose m : ℝ) := by
      have q := Int.alternating_sum_range_choose_eq_choose (n := v-r-1) (m := m)
      rw [show v-r-1+1 = v-r by omega] at q
      exact_mod_cast q
    rw [e]
    simp [ind,h,h.ne',mul_left_comm]

def binMoment {E : Type*} (s : Finset E) (p : ℝ) (X : Finset E → ℕ) (k : ℕ) :=
  avg s p (fun u => (X u).choose k)

lemma sieve_mean {E : Type*} (s : Finset E) (p : ℝ) (X : Finset E → ℕ) (r m : ℕ) :
    sieve r m (binMoment s p X) =
    avg s p (fun u => sieve r m (fun k => (X u).choose k)) := by
  unfold sieve
  rw [avg_sum s p _ (fun j u => (-1:ℝ)^j * ((j+r).choose r : ℝ) * ((X u).choose (j+r) : ℝ))]
  apply sum_congr rfl
  intro j _
  unfold binMoment avg
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  ring

theorem bonferroni {E : Type*} (s : Finset E) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (X : Finset E → ℕ) (r m : ℕ) :
    sieve r (2*m+1) (binMoment s p X) ≤ prob s p (fun u => X u = r) ∧
    prob s p (fun u => X u = r) ≤ sieve r (2*m) (binMoment s p X) := by
  rw [sieve_mean,sieve_mean]
  constructor <;> apply avg_mono _ _ hp <;> intro u _ <;>
    rw [sieve_point] <;> simp [pow_succ,pow_mul] <;> split <;> first | positivity | (simp; positivity)

lemma sieve_const (a : ℝ) (r : ℕ) :
    Tendsto (fun m => sieve r m (fun k => a^k / k.factorial)) atTop (𝓝 (poissonMass a r)) := by
  have h : HasSum (fun j : ℕ => (-a)^j / j.factorial) (exp (-a)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  apply ((h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).mul_const (a^r / r.factorial)).congr'
  apply Eventually.of_forall
  intro m
  simp only [Function.comp_apply,sieve,sum_mul]
  apply sum_congr rfl
  intro j _
  have c := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_choose_mul_factorial_mul_factorial j r)
  simp only [Nat.cast_mul] at c
  rw [pow_add,neg_pow]
  field_simp
  rw [← c]
  ring

lemma sieve_converges {M : ℕ → ℕ → ℝ} {a : ℝ}
    (h : ∀ k, Tendsto (fun n => M n k) atTop (𝓝 (a^k / k.factorial))) (r m : ℕ) :
    Tendsto (fun n => sieve r m (M n)) atTop
      (𝓝 (sieve r m (fun k => a^k / k.factorial))) := by
  unfold sieve
  exact tendsto_finsetSum _ fun j _ => (h (j+r)).const_mul _

/-- Pointwise convergence to every atom of a Poisson law via binomial moments. -/
theorem poisson_of_moments {E : ℕ → Type*} (s : ∀ n, Finset (E n)) {p : ℕ → ℝ}
    (hp : Valid p) (X : ∀ n, Finset (E n) → ℕ) {a : ℝ}
    (h : ∀ k, Tendsto (fun n => binMoment (s n) (p n) (X n) k) atTop
      (𝓝 (a^k / k.factorial))) (r : ℕ) :
    Tendsto (fun n => prob (s n) (p n) (fun u => X n u = r)) atTop (𝓝 (poissonMass a r)) := by
  have ha := sieve_const a r
  have hb := sieve_converges (M := fun n => binMoment (s n) (p n) (X n)) h r
  apply tendsto_order.mpr
  constructor
  · intro b hlt
    obtain ⟨m,hm⟩ := eventually_atTop.mp (ha.eventually (lt_mem_nhds hlt))
    filter_upwards [(hb (2*m+1)).eventually (lt_mem_nhds (hm (2*m+1) (by omega)))] with n hn
    exact lt_of_lt_of_le hn (bonferroni _ (hp.closed n) (X n) r m).1
  · intro b hlt
    obtain ⟨m,hm⟩ := eventually_atTop.mp (ha.eventually (gt_mem_nhds hlt))
    filter_upwards [(hb (2*m)).eventually (gt_mem_nhds (hm (2*m) (by omega)))] with n hn
    exact lt_of_le_of_lt (bonferroni _ (hp.closed n) (X n) r m).2 hn
end RT
