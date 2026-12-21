module

public import RandomThresholds.InternalEdges

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {p : ℝ} {n B : ℕ}

lemma pow_absent (hp : p ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    (1-p)^k ≤ exp (-p*k) := by
  rw [mul_comm,exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hp.2)
    (by linarith only [add_one_le_exp (-p)]) k

lemma clique_tail (hp : p ∈ Set.Icc (0:ℝ) 1) (half : p ≤ 1/2)
    (hn : 0 < n) (hl : 1 ≤ L n) (hb : 16*L n ≤ B) :
    law false n p (fun R => ¬ CliqueLimit R B) ≤ exp (-L n) := by
  apply (clique_bound n B hp).trans
  have g := pow_absent (p := 1-p) ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩ (B.choose 2)
  rw [sub_sub_cancel] at g
  apply (mul_le_mul_of_nonneg_left g (pow_nonneg (Nat.cast_nonneg _) _)).trans
  have e : (n:ℝ)^B = exp (B*L n) := by rw [exp_nat_mul,exp_L hn]
  rw [e,← exp_add,exp_le_exp,Nat.cast_choose_two]
  have b₁ : 1 ≤ (B:ℝ) := by linarith only [hl,hb]
  have e₁ := mul_le_mul_of_nonneg_right half
    (show 0 ≤ B*((B:ℝ)-1)/2 from by have := sub_nonneg.mpr b₁; positivity)
  nlinarith only [e₁,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) B),
    mul_le_mul_of_nonneg_left b₁ (show 0 ≤ L n by linarith),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) B),hl]

def cliqueCap (n : ℕ) := ⌈16*L n⌉₊

lemma cap_lower (n : ℕ) : 16*L n ≤ cliqueCap n := Nat.le_ceil _

lemma cap_upper (hl : 1 ≤ L n) : (cliqueCap n:ℝ) ≤ 17*L n := by
  have g := Nat.ceil_lt_add_one (show 0 ≤ 16*L n by linarith)
  unfold cliqueCap
  linarith

lemma central_numbers : ∀ᶠ n : ℕ in atTop,
    1 < n ∧ 1 ≤ L n ∧ 1 ≤ (cliqueCap n:ℝ) ∧ 100*cliqueCap n ≤ (n:ℝ) ∧
    1000*(cliqueCap n:ℝ)^2*L n ≤ L n^4 := by
  filter_upwards [eventually_gt_atTop 1,log_top.eventually (eventually_ge_atTop 300000),
    (logpow_small 1).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1700))] with n hn e h
  change 300000 ≤ L n at e
  change L n^1/n < 1/1700 at h
  rw [pow_one,div_lt_iff₀ (by positivity : (0:ℝ)<n)] at h
  have hl : 1 ≤ L n := by linarith
  have hu := cap_upper hl
  refine ⟨hn,hl,by linarith [cap_lower n],by linarith,?_⟩
  have p : 0 ≤ L n := by linarith
  have he := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (cliqueCap n)) hu 2
  linarith only [mul_le_mul_of_nonneg_right he p,
    mul_le_mul_of_nonneg_right (show 289000 ≤ L n by linarith) (pow_nonneg p 3)]

lemma clique_cap_tail (hp : p ∈ Set.Icc (0:ℝ) 1) (half : p ≤ 1/2)
    (hn : 0 < n) (hl : 1 ≤ L n) :
    law false n p (fun R => ¬ CliqueLimit R (cliqueCap n)) ≤ exp (-L n) :=
  clique_tail hp half hn hl (cap_lower _)
end RT
