module

public import RandomThresholds.ComplementRigid

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

lemma geo_profile {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (A : Finset (Edge n) → Prop) (B : Finset (Fin n) → Finset (Edge n) → Prop)
    (cover : ∀ u, u ⊆ edges false n → A u → ∃ U : Finset (Fin n), U.Nonempty ∧ B U u)
    (h : ∀ U : Finset (Fin n), 0 < U.card →
      (n.choose U.card:ℝ) * prob (edges false n) p (B U) ≤ symRate n * (1/2:ℝ)^U.card) :
    prob (edges false n) p A ≤ symRate n := by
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
  have z : ∑ k ∈ range n, symRate n * (1/2:ℝ)^(k+1) ≤ symRate n := by
    rw [← mul_sum]
    apply mul_le_of_le_one_right (symRate_pos n).le
    exact (geom_upper (x:=1/2) (by norm_num) (by norm_num) n).trans (by norm_num)
  apply le_trans _ z
  apply sum_le_sum
  intro k hk
  have e : 0 < (n.choose (k+1):ℝ) := by exact_mod_cast Nat.choose_pos (mem_range.mp hk)
  have g : prob (edges false n) p (Y k) ≤
      (powersetCard (k+1) (univ : Finset (Fin n))).card * (symRate n * (1/2:ℝ)^(k+1)/(n.choose (k+1):ℝ)) := by
    apply cover_bound _ hp _ _ B _ (fun _ _ hh => hh)
    intro U hu
    have eq := (mem_powersetCard.mp hu).2
    rw [le_div_iff₀ e,mul_comm,← eq]
    exact h U (by omega)
  rwa [card_powersetCard,card_univ,Fintype.card_fin,mul_div_cancel₀ _ e.ne'] at g

variable {n k : ℕ} {r : ℝ}

lemma geo_large (_o : RateOrder n) (h : L n ≤ k) (a : 0 ≤ r) (b : r ≤ 1/4) :
    r^k ≤ symRate n * (1/2:ℝ)^k := by
  have e : 1/2 ≤ exp (-(1/100)) := by linarith only [add_one_le_exp (-(1/100))]
  have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) e k
  rw [← exp_nat_mul] at g
  have v : (1/2:ℝ)^k ≤ symRate n :=
    g.trans (exp_le_exp.mpr (by linarith only [h]))
  apply (pow_le_pow_left₀ a b k).trans
  rw [show (1/4:ℝ) = 1/2*(1/2) by norm_num,mul_pow]
  exact mul_le_mul_of_nonneg_right v (by positivity)

lemma geo_small (o : RateOrder n) (hk : 0 < k) (a : 0 ≤ r) (h : r ≤ symRate n/2) :
    r^k ≤ symRate n*(1/2:ℝ)^k := by
  apply (pow_le_pow_left₀ a h k).trans
  rw [show symRate n / 2 = symRate n*(1/2) by ring,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (symRate_pos n).le
    (by linarith only [symRate_small o.large]) hk.ne') (by positivity)

end RT
