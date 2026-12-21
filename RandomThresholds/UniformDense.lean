module

public import RandomThresholds.CentralRate
public import RandomThresholds.DecimalBounds

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

/-- The uniform O(1/n) error on the full dense half-interval. -/
theorem dense_uniform_rate : ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Icc (1/2:ℝ) 1,
    |law true n p Core - Dcore (n*(1-p))| ≤ 27131/(n:ℝ) := by
  filter_upwards [eventually_ge_atTop 8,log_top.eventually (eventually_ge_atTop 1),
    secondary_eventual,mutual_uniform_rate] with n hn hl e g
  intro p hp
  have hc : p ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hp.1],hp.2⟩
  rcases le_total (n*(1-p)) (L n^4) with h|h
  · exact dense_band_error hn hl e hc h
  have a := g p hp h
  have b := dc_tail_log (by omega) hl h
  have c : law true n p Core ≤ 1 := (prob_bounds _ _ hc _).2
  have d := dc_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hp.2))
  rw [abs_le]
  constructor
  · have l : 4/(n:ℝ) ≤ 27131/n := by gcongr; norm_num
    linarith only [a,d,l]
  · have l : 2/(n:ℝ) ≤ 27131/n := by gcongr; norm_num
    linarith only [b,c,l]

theorem dense_uniform_agreement : ∀ᶠ n : ℕ in atTop, ∀ p ∈ Set.Icc (1/2:ℝ) 1,
    law true n p (fun R => ¬(Core R ↔ Z R = 0)) ≤ 1731/(n:ℝ) := by
  filter_upwards [eventually_ge_atTop 8,log_top.eventually (eventually_ge_atTop 1),
    secondary_eventual,mutual_uniform_rate] with n hn hl e g
  intro p hp
  have hc : p ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hp.1],hp.2⟩
  simp_rw [← no_bad_iff_zero]
  rcases le_total (n*(1-p)) (L n^4) with h|h
  · have a := secondary_bound hl (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp.2)) h
    have f := (div_le_div_of_nonneg_right a (Nat.cast_nonneg n)).trans e
    have r : law true n p (fun R => ¬(Core R ↔ NoBad R)) ≤ prob (edges true n) p guardedFaults :=
      prob_mono _ _ hc (fun _ _ l => by_contra fun v => l (guard_core_iff v))
    apply (r.trans (guarded_fault_bound hn hc)).trans
    rw [le_div_iff₀ (by positivity)]
    have z := add_le_add (primary_bound (mul_nonneg
      (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hp.2))) f
    norm_num at z
    refine le_trans ?_ z
    exact le_of_eq (by unfold guardFactor secondaryCost; field_simp; ring)
  · have a : law true n p (fun R => ¬(Core R ↔ NoBad R)) ≤
        prob (edges true n) p (fun u => ¬Core (net true u)) := by
      apply prob_mono _ _ hc
      intro u _ e c
      exact e (iff_of_true c (noFold_noBad net_loop (core_noFold net_loop c)))
    rw [prob_not] at a
    have b := g p hp h
    change _ ≤ 1 - law true n p Core at a
    have l : 4/(n:ℝ) ≤ 1731/n := by gcongr; norm_num
    linarith only [a,b,l]

/-- Quantified lower envelope, with a specific point realizing the matching upper bound. -/
theorem sharp_envelope_rate :
    ∃ s ∈ Set.Ioo (1.067110014815:ℝ) 1.067110014816,
    slope s = 0 ∧ Dcore s ∈ Set.Ioo 0.880927572210 0.880927572213 ∧
    ∀ᶠ n : ℕ in atTop,
      (∀ p ∈ Set.Icc (1/2:ℝ) 1, Dcore s - 27131/n ≤ law true n p Core) ∧
      1-s/n ∈ Set.Icc (1/2:ℝ) 1 ∧
      |law true n (1-s/n) Core - Dcore s| ≤ denseCost s/n := by
  obtain ⟨s,hs,hz,dc,hm,_⟩ := dense_sharp_digits
  have sp : 0 < s := by linarith [hs.1]
  refine ⟨s,hs,hz,dc,?_⟩
  filter_upwards [dense_uniform_rate,eventually_ge_atTop 2,endpoint_eventual sp] with n g hn h
  have ep := endpoint_valid s n
  have e := dense_core_error hn (Set.Ioo_subset_Icc_self ep)
  have eq : (n:ℝ)*(1-endpointRate s n) = s := h.2.1
  rw [eq,h.1] at e
  refine ⟨?_,by rw [← h.1]; exact ⟨h.2.2,ep.2.le⟩,e⟩
  intro p hp
  have a := (abs_le.mp (g p hp)).1
  have b : Dcore s ≤ Dcore (n*(1-p)) := by
    by_cases he : (n:ℝ)*(1-p) = s
    · rw [he]
    exact (hm _ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp.2)) he).le
  linarith only [a,b]
end RT
