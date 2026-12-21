module

public import RandomThresholds.EndpointError

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {a b p : ℝ}

def qualifying (a : ℝ) := a-a^2/2

lemma qualifying_lip (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |qualifying a - qualifying b| ≤ |a-b| := by
  have e : qualifying a - qualifying b = (a-b)*(1-(a+b)/2) := by unfold qualifying; ring
  rw [e,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

lemma qualifying_abs (ha : a ∈ Set.Icc (0:ℝ) 1) : |qualifying a| ≤ 1/2 := by
  rw [qualifying,abs_le]
  constructor <;> nlinarith [ha.1,ha.2,sq_nonneg (1-a)]

lemma mean_identity (n : ℕ) (p : ℝ) :
    pairMean n p - mu (n*(1-p)) =
      (n*(1-p))^2*(qualifying (endpointProb n p) - qualifying (exp (-2*(n*(1-p))))) -
        n*(1-p)^2*qualifying (endpointProb n p) := by
  rw [pairMean,pairProb,Nat.cast_choose_two,mu,
    show -4*((n:ℝ)*(1-p)) = -2*(n*(1-p)) + -2*(n*(1-p)) by ring,exp_add]
  unfold qualifying
  ring

def meanCost (t : ℝ) := t^2/2+4*t^3+2*t^4

theorem pair_mean_error (hn : 2 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |pairMean n p - mu (n*(1-p))| ≤ meanCost (n*(1-p))/n := by
  have ha : endpointProb n p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨pow_nonneg hp.1 _,pow_le_one₀ hp.1 hp.2⟩
  have hb : exp (-2*(n*(1-p))) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp.2)))⟩
  have e := (qualifying_lip ha hb).trans (endpoint_error hn hp)
  rw [mean_identity]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (show 0 ≤ (n:ℝ)*(1-p)^2 by positivity)]
  apply (add_le_add (mul_le_mul_of_nonneg_left e (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (qualifying_abs ha) (by positivity))).trans
  apply le_of_eq
  unfold meanCost
  field_simp
  ring

lemma mu_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ mu t := by
  have h := exp_le_one_iff.mp (dc_le ht)
  linarith
end RT
