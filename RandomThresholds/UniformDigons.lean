module

public import RandomThresholds.DigonPoisson
public import RandomThresholds.Reassembly

@[expose] public section
noncomputable section
namespace RT
open Real Filter Topology

lemma realize_log_t (l : Filter ℝ) (hl : l = atBot ∨ l = atTop ∨ ∃ c, l = 𝓝 c) :
    ∃ q, Valid q ∧ Tendsto (fun n => log (t q n)) atTop l := by
  have hh : Tendsto (fun n => 2*L n - L n) atTop atTop := by
    simpa only [two_mul,add_sub_cancel_right] using log_top
  obtain ⟨r,hr,h⟩ := realize_scaled (h := fun n => 2*L n) log_top hh l hl
  let f := fun n => exp (2*L n*r n-L n) / (n:ℝ)
  let q := fun n => if 1 < n then 1-f n else (1:ℝ)/2
  refine ⟨q,?_,h.congr' ?_⟩
  · intro n
    unfold q
    split
    · rename_i hn
      have he : (1:ℝ) < n := by exact_mod_cast hn
      have hn' : 0 < (n:ℝ) := by positivity
      have lg : 0 < L n := log_pos he
      have hf : f n < 1 := by
        unfold f
        rw [div_lt_one hn',(lt_log_iff_exp_lt hn').symm]
        change 2*L n*r n-L n < L n
        nlinarith only [mul_lt_mul_of_pos_left (hr n).2 lg]
      exact ⟨sub_pos.mpr hf,sub_lt_self _ (div_pos (exp_pos _) hn')⟩
    · norm_num
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : (n:ℝ) ≠ 0 := by positivity
    simp [t,q,hn,f,mul_div_cancel₀ _ hn']

variable {p : ℕ → ℝ}

lemma exp_log_t (hp : Valid p) : (fun n => exp (log (t p n))) =ᶠ[atTop] t p := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact exp_log (mul_pos (by positivity) (sub_pos.mpr (hp n).2))

lemma no_bad_uniform (hp : Valid p) :
    Approx (fun n => law true n (p n) NoBad) (fun n => Dcore (t p n)) := by
  apply reassemble (fun n r => log ((n:ℝ)*(1-r)))
    (fun n r => law true n r NoBad - Dcore ((n:ℝ)*(1-r))) realize_log_t _ _ _ hp
  · intro q hq e
    have g : Tendsto (t q) atTop (𝓝 0) :=
      (tendsto_exp_atBot.comp e).congr' (exp_log_t hq)
    have h := (no_bad_window hq g).sub ((dc_cont.tendsto 0).comp g)
    rw [sub_self] at h
    exact h
  · intro q hq e
    have g : Tendsto (t q) atTop atTop := (tendsto_exp_atTop.comp e).congr' (exp_log_t hq)
    have h := (no_bad_large hq g).sub (dc_top.comp g)
    rw [sub_self] at h
    exact h
  · intro q hq c e
    have g : Tendsto (t q) atTop (𝓝 (exp c)) := e.rexp.congr' (exp_log_t hq)
    have h := (no_bad_window hq g).sub ((dc_cont.tendsto _).comp g)
    rw [sub_self] at h
    exact h

theorem dense_core_uniform (hp : Valid p) (h : ∀ᶠ n in atTop, t p n ≤ L n^4) :
    Approx (fun n => law true n (p n) Core) (fun n => Dcore (t p n)) := by
  have he := (show Tendsto _ _ _ from digon_approx hp h).add (no_bad_uniform hp)
  rw [zero_add] at he
  exact he.congr' (Eventually.of_forall fun n => by dsimp only; ring)
end RT
