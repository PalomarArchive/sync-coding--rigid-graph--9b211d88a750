module

public import RandomThresholds.PowerTable

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma exp_unit_diff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |exp (-a)-exp (-b)| ≤ |a-b| :=
  (exp_negative_diff _ _).trans (mul_le_of_le_one_right (abs_nonneg _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (le_min ha hb))))

lemma empty_power_diff (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |(p^(n.choose 2))^2 - exp (-(n*(n*(1-p))))| ≤ (n*(1-p))^2 + n*(1-p) := by
  have b := sub_nonneg.mpr hp.2
  have a : exp (-(1-p)) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr b)⟩
  have z : (↑(n.choose 2*2):ℝ) = (n:ℝ)^2-n := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_choose_two]
    ring
  have v := (unit_power_lip hp a (n.choose 2*2)).trans
    (mul_le_mul_of_nonneg_left (unit_exp_diff hp) (Nat.cast_nonneg _))
  rw [← exp_nat_mul,mul_neg,z] at v
  have c : 0 ≤ (n:ℝ)^2-n := z ▸ Nat.cast_nonneg _
  have e := exp_unit_diff (mul_nonneg c b) (show 0 ≤ (n:ℝ)*(n*(1-p)) by positivity)
  rw [show ((n:ℝ)^2-n)*(1-p)-n*(n*(1-p)) = -(n*(1-p)) by ring,
    abs_neg,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) b)] at e
  rw [← pow_mul]
  apply (abs_sub_le _ _ _).trans
  apply (add_le_add v e).trans
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (1-p))]

lemma proxy_zero_shift (n : ℕ) (hn : 0 < n) {D : ℝ} (h : 0 ≤ D) :
    |proxy n D 0-exp (-(n*D))| ≤ n*D*D := by
  have e : exp (-(D-L n)) = n * exp (-D) := by
    rw [show -(D-L n) = L n + -D by ring,exp_add,exp_L hn]
  rw [proxy,add_zero,e]
  apply (exp_unit_diff (by positivity) (by positivity)).trans
  have a := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr h))
    (show 0 ≤ n*D by positivity)
  have b := mul_le_mul_of_nonneg_left (add_one_le_exp (-D))
    (show 0 ≤ n*D by positivity)
  rw [abs_le]
  constructor <;> linarith only [a,b,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg D)]

end RT
