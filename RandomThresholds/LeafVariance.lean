module

public import RandomThresholds.LeafPair

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ}
def leafCorr (d : Bool) (n : ℕ) (p : ℝ) :=
  (1 + 4 * ((n:ℝ)^2*p)⁻¹)/(1-p)^(b d)

lemma leaf_pair_bound (d : Bool) (hn : 3 ≤ n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (i j : Fin n) :
    prob (edges d n) p (fun u => hits d u i = 1 ∧ hits d u j = 1) ≤
      (if i = j then oneMass (b d*(n-1)) p else 0) +
      oneMass (b d*(n-1)) p ^ 2 * leafCorr d n p := by
  have hq := sub_pos.mpr hp.2
  have hr := hp.1
  have bn : 1 ≤ b d := by cases d <;> decide
  by_cases ne : i = j
  · subst j
    simp only [ite_true,and_self,hits,prob_one p (star_sub d i),star_card]
    apply le_add_of_nonneg_right
    unfold leafCorr; positivity
  rw [ite_eq_right ne,zero_add,leaf_pair d ne,leafCorr,← mul_div_assoc,le_div_iff₀ (pow_pos hq _),
    add_mul,mul_add (_ ^ 2),mul_one]
  apply add_le_add
  · rw [mul_comm ((1-p)^b d),mul_assoc,← sq,← mul_pow]
    apply pow_le_pow_left₀ (by unfold oneMass; positivity)
    unfold oneMass
    rw [mul_assoc,← pow_add,show b d*(n-2)-1+b d = b d*(n-1)-1 by
      cases d <;> norm_num [b] <;> omega]
    gcongr
    omega
  have pos : (0:ℝ)<n := by positivity
  rw [← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have coeff : (b d:ℝ)*p*((n:ℝ)^2*p) ≤ (↑(b d*(n-1))*p:ℝ)^2*4 := by
    rw [Nat.cast_mul,Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
    have aux : (n:ℝ)^2 ≤ ((n:ℝ)-1)^2*4 := by
      have h : (3:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hb : (1:ℝ) ≤ b d := by exact_mod_cast bn
    have hb2 : (b d:ℝ) ≤ (b d:ℝ)^2 := by nlinarith
    have e := mul_le_mul hb2 aux (sq_nonneg _) (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg p)]
  unfold oneMass
  rw [mul_pow (_ * p),← pow_mul,← pow_mul]
  calc
    _ = (b d:ℝ)*p*((n:ℝ)^2*p) *
        (1-p)^(b d-1+b d*(n-2)*2+b d) := by rw [pow_add,pow_add]; ring
    _ ≤ (↑(b d*(n-1))*p:ℝ)^2*4 * (1-p)^((b d*(n-1)-1)*2) := by
      apply mul_le_mul coeff _ (by positivity) (by positivity)
      apply pow_le_pow_of_le_one hq.le (sub_le_self _ hr.le)
      cases d <;> norm_num [b] <;> omega
    _ = _ := by ring

lemma leaf_cast (d : Bool) (u : Finset (Edge n)) : (J d u:ℝ) = ∑ i, ind (hits d u i = 1) := by
  unfold J leaves
  rw [← sum_boole]
  apply sum_congr rfl
  intro i _
  by_cases h : hits d u i = 1 <;> simp [ind,h]

theorem leaf_second (d : Bool) (hn : 3 ≤ n) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    avg (edges d n) p (fun u => (J d u:ℝ)^2) ≤
      leafMean d n p + leafMean d n p ^ 2 * leafCorr d n p := by
  let f := fun i j (u : Finset (Edge n)) => ind (hits d u i = 1 ∧ hits d u j = 1)
  have eq (u : Finset (Edge n)) : (J d u:ℝ)^2 = ∑ i, ∑ j, f i j u := by
    rw [sq,leaf_cast,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases h : hits d u i = 1 <;> simp [f,ind,h]
  simp_rw [eq]
  rw [avg_sum _ _ _ (fun i u => ∑ j, f i j u)]
  calc
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ((if i = j then oneMass (b d*(n-1)) p else 0) +
        oneMass (b d*(n-1)) p ^ 2 * leafCorr d n p) := by
      apply sum_le_sum
      intro i _
      rw [avg_sum _ _ _ (f i)]
      exact sum_le_sum fun j _ => leaf_pair_bound d hn hp i j
    _ = _ := by simp [sum_add_distrib,leafMean]; ring
end RT
