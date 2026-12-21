module

public import RandomThresholds.ExplicitCentral

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

theorem LargeSize.dense_rate (h : LargeSize n) : ∀ p ∈ Set.Icc (1/2:ℝ) 1,
    |law true n p Core - Dcore (n*(1-p))| ≤ 27131/(n:ℝ) := by
  have hn : 8 ≤ n := by have := h.size;omega
  have hl : 1 ≤ L n := by linarith [h.high]
  have e := h.secondary
  have g := h.rate.mutual_bound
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

theorem LargeSize.dense_agreement (h : LargeSize n) : ∀ p ∈ Set.Icc (1/2:ℝ) 1,
    law true n p (fun R => ¬(Core R ↔ Z R = 0)) ≤ 1731/(n:ℝ) := by
  have hn : 8 ≤ n := by have := h.size;omega
  have hl : 1 ≤ L n := by linarith [h.high]
  have e := h.secondary
  have g := h.rate.mutual_bound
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

end RT
