module

public import Mathlib.Tactic.LinearCombination
public import RandomThresholds.JointIsolates
public import RandomThresholds.LowerTail

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

lemma scaled_choose_limit {s : ℕ → ℝ} {a : ℝ}
    (ha : Tendsto (fun n : ℕ => n*s n) atTop (𝓝 a)) (k : ℕ) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ)*(s n)^k) atTop (𝓝 (a^k / k.factorial)) := by
  have h0 : Tendsto s atTop (𝓝 0) := by
    have h := ha.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have np : (n:ℝ) ≠ 0 := by positivity
    field_simp
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := (ih.mul (ha.sub (h0.const_mul (k:ℝ)))).div_const ((k:ℝ)+1)
    rw [mul_zero,sub_zero] at hh
    have he : a^k / k.factorial * a / ((k:ℝ)+1) = a^(k+1) / (k+1).factorial := by
      rw [Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      simp only [div_eq_mul_inv,mul_inv_rev]; ring
    rw [he] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hn,Nat.cast_add,Nat.cast_one] at e
    rw [div_eq_iff (by positivity)]
    rw [pow_succ]
    linear_combination -((s n)^k * s n) * e

variable {p : ℕ → ℝ} {c : ℝ}

lemma window_small (d : Bool) (hp : Valid p) (hs : Tendsto (shift d p) atTop (𝓝 c)) :
    Tendsto p atTop (𝓝 0) ∧ Tendsto (fun n => L n * p n) atTop (𝓝 0) := by
  have up : ∀ᶠ n in atTop, p n ≤ 2*(L n / n) := by
    filter_upwards [hs.eventually (gt_mem_nhds (show c < c+1 by linarith)),
      log_top.eventually (eventually_ge_atTop (c+1)),eventually_gt_atTop 0] with n h hl hn
    change (b d:ℝ)*n*p n - L n < c+1 at h
    change c+1 ≤ L n at hl
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < n)]
    have a : (1:ℝ) ≤ b d := by cases d <;> norm_num [b]
    have e := mul_le_mul_of_nonneg_right a (mul_nonneg (Nat.cast_nonneg n) (hp n).1.le)
    linarith only [e,h,hl]
  have g := (logpow_small 1).const_mul 2
  rw [mul_zero] at g
  have j := (logpow_small 2).const_mul 2
  rw [mul_zero] at j
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g
      (Eventually.of_forall fun n => (hp n).1.le) (by simpa using up)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds j ?_ ?_
    · filter_upwards [log_top.eventually (eventually_ge_atTop 0)] with n hn
      exact mul_nonneg hn (hp n).1.le
    · filter_upwards [log_top.eventually (eventually_ge_atTop 0),up] with n hn hu
      apply (mul_le_mul_of_nonneg_left hu (show 0 ≤ L n from hn)).trans
      exact le_of_eq (by ring)

lemma log_absent {r : ℝ} (h : r ∈ Set.Ioo (0:ℝ) 1) :
    -r ≤ log (1-r)*(1-r) ∧ log (1-r) ≤ -r := by
  have hq := sub_pos.mpr h.2
  have he := log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [log_inv] at he
  have b := mul_le_mul_of_nonneg_right he hq.le
  rw [sub_mul,inv_mul_cancel₀ hq.ne',one_mul] at b
  constructor <;> linarith [log_le_sub_one_of_pos hq]

lemma mean_iso_window (d : Bool) (hp : Valid p) (hs : Tendsto (shift d p) atTop (𝓝 c)) :
    Tendsto (fun n => meanIso d n (p n)) atTop (𝓝 (exp (-c))) := by
  obtain ⟨h0,hL⟩ := window_small d hp hs
  have q := (tendsto_const_nhds (x := (1:ℝ))).sub h0
  have up := hs.neg.add (h0.const_mul (b d:ℝ))
  have low := (up.sub hL).div q (by norm_num)
  simp only [mul_zero,add_zero,sub_zero,div_one] at low up
  have loglim : Tendsto (fun n => L n + ↑(b d * (n-1)) * log (1-p n)) atTop (𝓝 (-c)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low up ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have he := mul_le_mul_of_nonneg_left (log_absent (hp n)).1
        (Nat.cast_nonneg (α := ℝ) (b d * (n-1)))
      simp only [Pi.div_apply,shift,Nat.cast_mul,Nat.cast_sub hn,Nat.cast_one] at he ⊢
      rw [div_le_iff₀ (sub_pos.mpr (hp n).2)]
      linarith only [he]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have he := mul_le_mul_of_nonneg_left (log_absent (hp n)).2
        (Nat.cast_nonneg (α := ℝ) (b d * (n-1)))
      simp only [shift,Nat.cast_mul,Nat.cast_sub hn,Nat.cast_one] at he ⊢
      linarith only [he]
  apply loglim.rexp.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [meanIso,isoProb,L,exp_add,exp_log (show (0:ℝ) < n by positivity),
    exp_nat_mul,exp_log (sub_pos.mpr (hp n).2)]

theorem iso_moment_limit (d : Bool) (hp : Valid p) (hs : Tendsto (shift d p) atTop (𝓝 c))
    (k : ℕ) : Tendsto (fun n => binMoment (edges d n) (p n) (isoNumber d) k)
      atTop (𝓝 ((exp (-c))^k / k.factorial)) := by
  have up := scaled_choose_limit (s := fun n => isoProb d n (p n)) (mean_iso_window d hp hs) k
  have q := (tendsto_const_nhds (x := (1:ℝ))).sub (window_small d hp hs).1
  have h := up.div (q.pow (k.choose 2 * b d)) (by simp)
  rw [sub_zero,one_pow,div_one] at h
  exact h.congr' (Eventually.of_forall fun n => (iso_bin_moment d n k (hp n).2).symm)

def NumIsolates {n : ℕ} (R : Network (Fin n)) := (univ.filter (Isolate R)).card

lemma iso_num_net (d : Bool) {n : ℕ} (u : Finset (Edge n)) :
    NumIsolates (net d u) = isoNumber d u := by
  unfold NumIsolates isoNumber
  congr 1
  ext a
  simp [iso_iff]

/-- Every point mass in the critical window. Both graph and digraph cases use total isolation. -/
theorem isolate_poisson (d : Bool) (hp : Valid p) (hs : Tendsto (shift d p) atTop (𝓝 c))
    (r : ℕ) :
    Tendsto (fun n => law d n (p n) (fun R => NumIsolates R = r))
      atTop (𝓝 (poissonMass (exp (-c)) r)) := by
  simp only [law,iso_num_net]
  exact poisson_of_moments (edges d) hp (fun _ => isoNumber d) (iso_moment_limit d hp hs) r

lemma few_two_atoms (d : Bool) (n : ℕ) (p : ℝ) :
    law d n p FewIsolates = law d n p (fun R => NumIsolates R = 0) +
      law d n p (fun R => NumIsolates R = 1) := by
  unfold law prob avg
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  dsimp only
  rw [few_iff,iso_num_net]
  rcases Nat.eq_zero_or_pos (isoNumber d u) with h|h
  · simp [ind,h]
  · by_cases e : isoNumber d u = 1
    · simp [ind,e]
    · simp [ind,e,h.ne',show ¬ isoNumber d u ≤ 1 by omega]

theorem few_window (d : Bool) (hp : Valid p) (hs : Tendsto (shift d p) atTop (𝓝 c)) :
    Tendsto (fun n => law d n (p n) FewIsolates) atTop (𝓝 (A c)) := by
  simp_rw [few_two_atoms]
  have h := (isolate_poisson d hp hs 0).add (isolate_poisson d hp hs 1)
  simpa [poissonMass,A,F,add_mul,mul_comm] using h
end RT
