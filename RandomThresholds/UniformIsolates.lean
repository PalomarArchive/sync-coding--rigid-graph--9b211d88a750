module

public import RandomThresholds.IsolateWindow
public import RandomThresholds.Reassembly

@[expose] public section

noncomputable section
namespace RT
open Filter Topology Finset Real
open scoped Classical

lemma count_cast (d : Bool) {n : ℕ} (u : Finset (Edge n)) :
    countIso d u = (isoNumber d u : ℝ) := by
  unfold countIso isoNumber isoSet ind
  rw [sum_boole]

variable {p : ℕ → ℝ}

lemma above_mean (d : Bool) (hp : Valid p) (hs : Tendsto (shift d p) atTop atTop) :
    Tendsto (fun n => meanIso d n (p n)) atTop (𝓝 0) := by
  have h := tendsto_exp_neg_atTop_nhds_zero.comp
    (hs.atTop_add (tendsto_const_nhds (x := -(b d:ℝ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · apply Eventually.of_forall
    intro n
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr (hp n).2.le) _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have e := mul_le_mul_of_nonneg_left (log_absent (hp n)).2
    (Nat.cast_nonneg (α := ℝ) (b d * (n-1)))
  have pos : (0:ℝ) < n := by positivity
  have hlog : meanIso d n (p n) = exp (L n + ↑(b d * (n-1)) * log (1-p n)) := by
    rw [exp_add,exp_nat_mul,exp_log (sub_pos.mpr (hp n).2),L,exp_log pos]; rfl
  simp only [hlog,Function.comp_apply,exp_le_exp,shift,Nat.cast_mul,Nat.cast_sub hn,Nat.cast_one] at e ⊢
  linarith only [e,mul_le_mul_of_nonneg_left (hp n).2.le (Nat.cast_nonneg (α := ℝ) (b d))]

lemma no_isolate_lower (d : Bool) (n : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    1 - meanIso d n r ≤ law d n r (fun R => NumIsolates R = 0) := by
  unfold law
  have e : prob (edges d n) r (fun u => ¬NumIsolates (net d u) = 0) ≤ meanIso d n r := by
    rw [← first_moment]
    apply avg_mono _ _ hr
    intro u _
    dsimp only
    rw [iso_num_net,count_cast]
    by_cases h : isoNumber d u = 0
    · simp [ind,h]
    · simp [ind,h,show 1 ≤ isoNumber d u from Nat.one_le_iff_ne_zero.mpr h]
  rw [prob_not _ _ (fun u => NumIsolates (net d u) = 0)] at e
  linarith

theorem no_isolates_above (d : Bool) (hp : Valid p) (hs : Tendsto (shift d p) atTop atTop) :
    Tendsto (fun n => law d n (p n) (fun R => NumIsolates R = 0)) atTop (𝓝 1) := by
  have a := (tendsto_const_nhds (x := (1:ℝ))).sub (above_mean d hp hs)
  rw [sub_zero] at a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' a tendsto_const_nhds
    (Eventually.of_forall fun n => no_isolate_lower d n (hp.closed n))
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).2)

theorem few_above (d : Bool) (hp : Valid p) (hs : Tendsto (shift d p) atTop atTop) :
    Tendsto (fun n => law d n (p n) FewIsolates) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (no_isolates_above d hp hs) tendsto_const_nhds
    (Eventually.of_forall fun n => ?_)
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).2)
  rw [few_two_atoms]
  exact le_add_of_nonneg_right (prob_bounds _ _ (hp.closed n) _).1

theorem few_uniform (d : Bool) (hp : Valid p) :
    Approx (fun n => law d n (p n) FewIsolates) (fun n => A (shift d p n)) := by
  apply reassemble (fun n r => (b d:ℝ)*n*r - L n)
    (fun n r => law d n r FewIsolates - A ((b d:ℝ)*n*r - L n)) (shift_realize d) _ _ _ hp
  · intro q hq e
    have h := (few_below d hq e).sub (curveA.bot.comp e)
    rw [sub_self] at h
    exact h
  · intro q hq e
    have h := (few_above d hq e).sub (curveA.top.comp e)
    rw [sub_self] at h
    exact h
  · intro q hq c e
    have h := (few_window d hq e).sub ((curveA.cont.tendsto c).comp e)
    rw [sub_self] at h
    exact h

lemma small_valid (hp : Valid p) : Valid (small p) :=
  fun n => ⟨lt_min (hp n).1 (sub_pos.mpr (hp n).2),lt_of_le_of_lt (min_le_left _ _) (hp n).2⟩

lemma asym_small_eq (d : Bool) (p : ℕ → ℝ) (n : ℕ) :
    law d n (p n) Asym = law d n (small p n) Asym := by
  unfold small
  rcases le_total (p n) (1-p n) with e|e
  · rw [min_eq_left e]
  · rw [min_eq_right e,← law_asym_flip]

def ResidualSym {n : ℕ} (R : Network (Fin n)) := FewIsolates R ∧ ¬ Asym R

lemma residual_probability (d : Bool) (n : ℕ) (r : ℝ) :
    law d n r ResidualSym = law d n r FewIsolates - law d n r Asym := by
  unfold law prob avg
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  by_cases h : Asym (net d u)
  · simp [ind,ResidualSym,h,asym_few h]
  · simp [ind,ResidualSym,h]

/-- The critical window and both tails have been evaluated for the isolate event.
    This identifies exactly which exceptional symmetries remain to be bounded. -/
theorem asym_iff_residual (d : Bool) (hp : Valid p) :
    Approx (fun n => law d n (p n) Asym) (fun n => A ((b d:ℝ)*z p n - L n)) ↔
    Tendsto (fun n => law d n (small p n) ResidualSym) atTop (𝓝 0) := by
  have g : Approx (fun n => law d n (small p n) FewIsolates)
      (fun n => A ((b d:ℝ)*z p n - L n)) := by
    simpa [Approx,shift,z,small,mul_assoc] using few_uniform d (small_valid hp)
  unfold Approx at g ⊢
  simp_rw [residual_probability,asym_small_eq d p]
  constructor <;> intro h <;> have u := g.sub h <;> rw [sub_self] at u <;>
    exact u.congr' (Eventually.of_forall fun n => by dsimp only; ring)

theorem asym_window_upper (d : Bool) (hp : Valid p) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, law d n (p n) Asym < A ((b d:ℝ)*z p n - L n) + ε := by
  filter_upwards [(few_uniform d (small_valid hp)).close he] with n hn
  have h : law d n (small p n) Asym ≤ law d n (small p n) FewIsolates :=
    prob_mono _ _ ((small_valid hp).closed n) (fun _ _ => asym_few)
  rw [asym_small_eq d p]
  have e : (b d:ℝ)*z p n - L n = shift d (small p) n := by simp [z,shift,small,mul_assoc]
  rw [e]
  linarith only [hn.2,h]

/-- Below the threshold, the total number of isolates tends to infinity in probability. -/
theorem isolates_diverge (d : Bool) (hp : Valid p) (hs : Tendsto (shift d p) atTop atBot)
    (k : ℕ) : Tendsto (fun n => law d n (p n) (fun R => NumIsolates R ≤ k)) atTop (𝓝 0) := by
  have hm := mean_diverges d hp hs
  have h0 := (shift_small d hp hs).1
  have hh := (((tendsto_const_nhds (x := (1:ℝ))).sub h0).pow 2).inv₀ (by norm_num)
  have h := ((hm.inv_tendsto_atTop.add hh).sub (tendsto_const_nhds (x := (1:ℝ)))).const_mul 4
  norm_num at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  filter_upwards [hm.eventually (eventually_gt_atTop (2*(k:ℝ)))] with n hn
  change 2*(k:ℝ) < meanIso d n (p n) at hn
  apply small_count_bound d (hp n) _ (lt_of_le_of_lt (by positivity) hn)
  intro u hu
  rw [count_cast]
  change NumIsolates (net d u) ≤ k at hu
  rw [iso_num_net] at hu
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by norm_num)) hn.le
end RT
