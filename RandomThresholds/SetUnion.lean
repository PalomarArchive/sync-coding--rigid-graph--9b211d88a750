module

public import RandomThresholds.LocalGeometry

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

lemma choose_exp (n k : ℕ) (hk : 0 < k) :
    (n.choose k:ℝ) ≤ (exp 1 * n/k)^k := by
  apply (Nat.choose_le_pow_div k n).trans
  have e := mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp (k:ℝ) (Nat.cast_nonneg (α := ℝ) k) k)
    (pow_nonneg (div_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg k)) k)
  rw [show exp (k:ℝ) = (exp 1)^k by rw [← exp_nat_mul,mul_one]] at e
  rw [mul_div_assoc, mul_pow,mul_comm ((exp 1)^k)]
  apply le_trans _ e
  exact le_of_eq (by rw [div_pow]; field_simp)

lemma choose_scaled {n k : ℕ} {p : ℝ} (hk : 0 < k) (hp : 0 ≤ p) :
    (n.choose k:ℝ)*p^k ≤ (exp 1 * n/k*p)^k := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (choose_exp n k hk) (pow_nonneg hp _)

lemma geo_sets {n : ℕ} {r p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r) (lt : r < 1)
    (A : Finset (Edge n) → Prop) (B : Finset (Fin n) → Finset (Edge n) → Prop)
    (cover : ∀ u, u ⊆ edges false n → A u → ∃ U : Finset (Fin n), U.Nonempty ∧ B U u)
    (h : ∀ U : Finset (Fin n), 0 < U.card →
      (n.choose U.card:ℝ) * prob (edges false n) p (B U) ≤ r^U.card) :
    prob (edges false n) p A ≤ r/(1-r) := by
  let Y (k : ℕ) (u : Finset (Edge n)) := ∃ U ∈ powersetCard (k+1) (univ : Finset (Fin n)), B U u
  have cov : prob (edges false n) p A ≤ prob (edges false n) p (fun u => ∃ k ∈ range n, Y k u) := by
    apply prob_mono _ _ hp
    intro u hu ha
    obtain ⟨U,he,hb⟩ := cover u hu ha
    have le : U.card ≤ n := by simpa using card_le_univ U
    have pos := card_pos.mpr he
    exact ⟨U.card-1,mem_range.mpr (by omega),U,mem_powersetCard.mpr ⟨subset_univ _,by omega⟩,hb⟩
  apply cov.trans
  apply (prob_union_le _ _ hp _ Y).trans
  apply le_trans _ (geom_upper hr lt n)
  apply sum_le_sum
  intro k hk
  have e : 0 < (n.choose (k+1):ℝ) := by exact_mod_cast Nat.choose_pos (mem_range.mp hk)
  have g : prob (edges false n) p (Y k) ≤
      (powersetCard (k+1) (univ : Finset (Fin n))).card * (r^(k+1)/(n.choose (k+1):ℝ)) := by
    apply cover_bound _ hp _ _ B _ (fun _ _ hh => hh)
    intro U hu
    have eq := (mem_powersetCard.mp hu).2
    rw [le_div_iff₀ e,mul_comm,← eq]
    exact h U (by omega)
  rwa [card_powersetCard,card_univ,Fintype.card_fin,mul_div_cancel₀ _ e.ne'] at g

lemma geo_limit {r : ℕ → ℝ} (h : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => r n/(1-r n)) atTop (𝓝 0) := by
  have g := h.div ((tendsto_const_nhds (x := (1:ℝ))).sub h) (by simp)
  rw [zero_div] at g
  exact g

def Tiny {n : ℕ} (U : Finset (Fin n)) := U.card*L n^16 ≤ (n:ℝ)
def ThinSets {n : ℕ} (u : Finset (Edge n)) :=
  ∀ U : Finset (Fin n), U.Nonempty → Tiny U → (u ∩ inside U).card < 2*U.card
def tinyRate (n : ℕ) := (exp 1)^3 / L n^8

lemma tinyRate_zero : Tendsto tinyRate atTop (𝓝 0) := by
  have g := (log_top.inv_tendsto_atTop.pow 8).const_mul ((exp 1)^3)
  unfold tinyRate
  simpa [div_eq_mul_inv] using g
end RT
