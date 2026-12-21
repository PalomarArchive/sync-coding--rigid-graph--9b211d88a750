module

public import RandomThresholds.DegreeTV
public import RandomThresholds.CentralRate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ}

def symRate (n : ℕ) := exp (-(L n/100))
def trialMean (d : Bool) (n : ℕ) (p : ℝ) := (b d:ℝ)*n*p
def isoTarget (d : Bool) (n : ℕ) (p : ℝ) := exp (-(trialMean d n p - L n))

lemma symRate_pos (n : ℕ) : 0 < symRate n := exp_pos _

lemma symRate_small (hl : 1000000 ≤ L n) : symRate n ≤ 1/100 := by
  rw [symRate,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp (L n/100),hl])

lemma symRate_zero : Tendsto symRate atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp scaled_log_top

lemma symRate_dominates (hn : 0 < n) (hl : 1000000 ≤ L n) :
    10000*L n^2 ≤ n*(symRate n)^4 := by
  have e : (n:ℝ)*(symRate n)^4 = exp (L n * (24/25)) := by
    rw [symRate,← exp_nat_mul,← exp_L hn,← exp_add]
    congr 1
    norm_num
    ring
  rw [e]
  have g := pow_div_factorial_le_exp (L n*(24/25)) (by linarith) 3
  norm_num [Nat.factorial] at g
  linarith only [g,mul_le_mul_of_nonneg_right hl (sq_nonneg (L n)),sq_nonneg (L n)]

lemma b_range (d : Bool) : 1 ≤ (b d:ℝ) ∧ (b d:ℝ) ≤ 2 := by cases d <;> norm_num [b]

structure RateRange (d : Bool) (n : ℕ) (p : ℝ) : Prop where
  size : 100 ≤ n
  large : 1000000 ≤ L n
  valid : p ∈ Set.Ioo (0:ℝ) 1
  small : n*p ≤ 24*L n

variable {d : Bool}

lemma RateRange.budget (h : RateRange d n p) :
    1/(n:ℝ) ≤ symRate n^4 ∧ b d*p ≤ symRate n^4 ∧
    trialMean d n p * p ≤ symRate n^4 := by
  have hn := h.size
  have a : 0 < (n:ℝ) := by positivity
  have l := h.large
  have e := symRate_dominates (by omega) l
  have s := h.small
  have nn := h.valid.1
  have bnd := mul_le_mul_of_nonneg_right (b_range d).2 (show 0 ≤ n*p by positivity)
  have g := pow_le_pow_left₀ (by positivity : 0 ≤ n*p) s 2
  have z := mul_le_mul_of_nonneg_right (b_range d).2 (sq_nonneg (n*p))
  refine ⟨(div_le_iff₀ a).mpr ?_,le_of_mul_le_mul_left ?_ a,le_of_mul_le_mul_left ?_ a⟩
  · nlinarith only [e,l]
  · nlinarith only [e,l,bnd,s]
  · unfold trialMean
    linarith only [e,z,g,sq_nonneg (L n)]

lemma RateRange.p_small (h : RateRange d n p) :
    p ≤ symRate n^4 ∧ p ≤ 1/2 := by
  have a := (le_mul_of_one_le_left h.valid.1.le (b_range d).1).trans h.budget.2.1
  have e := pow_le_pow_left₀ (symRate_pos n).le (symRate_small h.large) 4
  exact ⟨a,a.trans (e.trans (by norm_num))⟩

lemma RateRange.exponent (h : RateRange d n p) {k : ℕ} (hk : k ≤ 3) :
    -2*symRate n^4 ≤ trialMean d n p + (↑(b d*(n-k)) : ℝ)*log (1-p) ∧
    trialMean d n p + (↑(b d*(n-k)) : ℝ)*log (1-p) ≤ 3*symRate n^4 := by
  obtain ⟨_,a,b'⟩ := h.budget
  have g := log_absent h.valid
  have hq := sub_pos.mpr h.valid.2
  have l : -p-2*p^2 ≤ log (1-p) := by
    apply le_of_mul_le_mul_right _ hq
    linarith only [g.1,mul_le_mul_of_nonneg_right h.p_small.2 (sq_nonneg p)]
  have u := mul_le_mul_of_nonneg_left g.2 (Nat.cast_nonneg (α := ℝ) (b d*(n-k)))
  have z := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) (b d*n))
  have m := mul_le_mul_of_nonpos_right
    (Nat.cast_le.mpr (Nat.mul_le_mul_left (b d) (Nat.sub_le n k))) (show log (1-p) ≤ 0 by
      linarith [h.valid.1])
  have c : (k:ℝ) ≤ 3 := by exact_mod_cast hk
  have r := mul_le_mul_of_nonneg_right c (mul_nonneg (Nat.cast_nonneg (α := ℝ) (b d)) h.valid.1.le)
  have hn := h.size
  unfold trialMean at b' ⊢
  rw [Nat.cast_mul,Nat.cast_sub (by omega : k ≤ n)] at u ⊢
  rw [Nat.cast_mul] at z
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : k ≤ n)] at m
  constructor <;> linarith only [m,z,b',a,u,r]
end RT
