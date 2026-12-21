module

public import RandomThresholds.Moments

@[expose] public section

noncomputable section
namespace RT
open Real Filter Topology

variable {p : ℕ → ℝ}

def shift (d : Bool) (p : ℕ → ℝ) (n : ℕ) := (b d:ℝ)*n*p n - L n

lemma logpow_small (k : ℕ) :
    Tendsto (fun n : ℕ => (L n)^k/(n:ℝ)) atTop (𝓝 0) := by
  apply ((tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp log_top).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [L,exp_neg,exp_log (show (0:ℝ)<n by positivity),div_eq_mul_inv]

lemma shift_small (d : Bool) (hp : Valid p) (hs : Tendsto (shift d p) atTop atBot) :
    Tendsto p atTop (𝓝 0) ∧ Tendsto (fun n => (L n)*p n) atTop (𝓝 0) := by
  have up : ∀ᶠ n in atTop, p n ≤ L n / n := by
    filter_upwards [hs.eventually (eventually_le_atBot 0),eventually_gt_atTop 0] with n h hn
    change (b d:ℝ)*n*p n - L n ≤ 0 at h
    rw [le_div_iff₀ (by positivity : (0:ℝ) < n)]
    have a : (1:ℝ) ≤ b d := by cases d <;> norm_num [b]
    have e := mul_le_mul_of_nonneg_right a
      (mul_nonneg (Nat.cast_nonneg n) (hp n).1.le)
    linarith only [e,h]
  constructor
  · simpa using tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (logpow_small 1)
      (f := p) (Eventually.of_forall fun n => (hp n).1.le) (by simpa using up)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (logpow_small 2) ?_ ?_
    · filter_upwards [log_top.eventually (eventually_ge_atTop 0)] with n hn
      exact mul_nonneg hn (hp n).1.le
    · filter_upwards [log_top.eventually (eventually_ge_atTop 0),up] with n hn hu
      simpa [sq,← mul_div_assoc] using mul_le_mul_of_nonneg_left hu (show 0 ≤ L n from hn)

lemma mean_lower {n : ℕ} {r : ℝ} (d : Bool) (hn : 0 < n) (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hl : (b d:ℝ)*n*r ≤ L n) (hc : L n * r + r ≤ 1) :
    exp (-( (b d:ℝ)*n*r - L n) - 1) ≤ meanIso d n r := by
  have hq := sub_pos.mpr hr.2
  have hlog := log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [log_inv] at hlog
  have h₁ := mul_le_mul_of_nonneg_right hlog hq.le
  rw [sub_mul,inv_mul_cancel₀ hq.ne',one_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (b d)) (Nat.cast_nonneg n))
  have h₃ := mul_le_mul_of_nonneg_right hl hr.1.le
  have h₄ : -(b d:ℝ)*n*r - 1 ≤ (b d:ℝ)*n*log (1-r) := by
    apply le_of_mul_le_mul_right _ hq
    linarith only [hc,h₂,h₃]
  have h₅ : (b d:ℝ)*n*log (1-r) ≤ (↑(b d * (n-1)) : ℝ)*log (1-r) := by
    apply mul_le_mul_of_nonpos_right _ (log_nonpos hq.le (sub_le_self _ hr.1.le))
    exact_mod_cast Nat.mul_le_mul_left (b d) (Nat.sub_le n 1)
  unfold meanIso isoProb
  rw [← exp_log (show (0:ℝ)<n by positivity),← exp_log (pow_pos hq (b d * (n-1))),
    ← exp_add,log_pow,exp_le_exp]
  rw [exp_log (show (0:ℝ)<n by positivity)]
  unfold L
  linarith only [h₄,h₅]

theorem mean_diverges (d : Bool) (hp : Valid p) (hs : Tendsto (shift d p) atTop atBot) :
    Tendsto (fun n => meanIso d n (p n)) atTop atTop := by
  obtain ⟨h0,hL⟩ := shift_small d hp hs
  have h := hL.add h0
  rw [zero_add] at h
  have g := (tendsto_neg_atBot_atTop.comp hs).atTop_add (tendsto_const_nhds (x := (-1:ℝ)))
  apply tendsto_atTop_mono' _ _ (tendsto_exp_atTop.comp g)
  filter_upwards [hs.eventually (eventually_le_atBot 0),h.eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop 0] with n e he hn
  exact mean_lower d hn (hp n) (sub_nonpos.mp e) (le_of_lt he)

theorem few_below (d : Bool) (hp : Valid p) (hs : Tendsto (shift d p) atTop atBot) :
    Tendsto (fun n => law d n (p n) FewIsolates) atTop (𝓝 0) :=
  few_limit d hp (shift_small d hp hs).1 (mean_diverges d hp hs)

theorem sparse_zero (d : Bool) (hp : Valid p) (hs : Tendsto (shift d p) atTop atBot)
    (P : ∀ n, Network (Fin n) → Prop)
    (hP : ∀ n (R : Network (Fin n)), Loopless R → P n R → FewIsolates R) :
    Tendsto (fun n => law d n (p n) (P n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (few_below d hp hs)
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1)
    (Eventually.of_forall fun n => prob_mono _ _ (hp.closed n) (fun _ _ => hP n _ net_loop))

theorem core_sparse_zero (d : Bool) (hp : Valid p) (hs : Tendsto (shift d p) atTop atBot) :
    Tendsto (fun n => law d n (p n) Core) atTop (𝓝 0) := by
  apply sparse_zero d hp hs (fun _ => Core)
  intro n R hl hc a c ha _
  exact by_contra fun ne => iso_not_core hl ne ha hc

def small (p : ℕ → ℝ) (n : ℕ) := min (p n) (1-p n)

theorem asym_zero (d : Bool) (hp : Valid p)
    (hs : Tendsto (fun n => (b d:ℝ) * z p n - L n) atTop atBot) :
    Tendsto (fun n => law d n (p n) Asym) atTop (𝓝 0) := by
  have hv : Valid (small p) := fun n =>
    ⟨lt_min (hp n).1 (sub_pos.mpr (hp n).2),lt_of_le_of_lt (min_le_left _ _) (hp n).2⟩
  have e : Tendsto (shift d (small p)) atTop atBot := by
    unfold shift; simpa [small,z,mul_assoc] using hs
  apply (sparse_zero d hv e (fun _ => Asym) (fun _ _ _ => asym_few)).congr'
  apply Eventually.of_forall
  intro n
  dsimp only [small]
  rcases le_total (p n) (1-p n) with a|a
  · rw [min_eq_left a]
  · rw [min_eq_right a,← law_asym_flip]

theorem rigid_zero (d : Bool) (hp : Valid p)
    (hs : Tendsto (fun n => (b d:ℝ) * z p n - L n) atTop atBot) :
    Tendsto (fun n => law d n (p n) Rigid) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (asym_zero d hp hs)
    (Eventually.of_forall fun n => (law_bounds d n (hp.closed n)).nn)
    (Eventually.of_forall fun n => (law_bounds d n (hp.closed n)).fst)
end RT
