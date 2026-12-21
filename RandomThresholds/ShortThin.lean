module

public import RandomThresholds.ShortCycles

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}

lemma geo_profile {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (A : Finset (Edge n) → Prop) (B : Finset (Fin n) → Finset (Edge n) → Prop)
    (cover : ∀ u, u ⊆ edges false n → A u → ∃ U : Finset (Fin n), U.Nonempty ∧ B U u)
    (h : ∀ U : Finset (Fin n), 0 < U.card →
      (n.choose U.card:ℝ) * prob (edges false n) p (B U) ≤ (1/(n:ℝ)) * (1/2:ℝ)^U.card) :
    prob (edges false n) p A ≤ (1/(n:ℝ)) := by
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
  have z : ∑ k ∈ range n, (1/(n:ℝ)) * (1/2:ℝ)^(k+1) ≤ (1/(n:ℝ)) := by
    rw [← mul_sum]
    apply mul_le_of_le_one_right (by positivity)
    exact (geom_upper (x:=1/2) (by norm_num) (by norm_num) n).trans (by norm_num)
  apply le_trans _ z
  apply sum_le_sum
  intro k hk
  have e : 0 < (n.choose (k+1):ℝ) := by exact_mod_cast Nat.choose_pos (mem_range.mp hk)
  have g : prob (edges false n) p (Y k) ≤
      (powersetCard (k+1) (univ : Finset (Fin n))).card * ((1/(n:ℝ)) * (1/2:ℝ)^(k+1)/(n.choose (k+1):ℝ)) := by
    apply cover_bound _ hp _ _ B _ (fun _ _ hh => hh)
    intro U hu
    have eq := (mem_powersetCard.mp hu).2
    rw [le_div_iff₀ e,mul_comm,← eq]
    exact h U (by omega)
  rwa [card_powersetCard,card_univ,Fintype.card_fin,mul_div_cancel₀ _ e.ne'] at g

variable {n k : ℕ} {r : ℝ}

lemma geo_large (o : LargeSize n) (h : 2*L n ≤ k) (a : 0 ≤ r) (b : r ≤ 1/4) :
    r^k ≤ (1/(n:ℝ)) * (1/2:ℝ)^k := by
  have e : 1/2 ≤ exp (-(1/2)) := by linarith only [add_one_le_exp (-(1/2))]
  have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) e k
  rw [← exp_nat_mul] at g
  have v : (1/2:ℝ)^k ≤ (1/(n:ℝ)) :=
    by
      have := o.size
      rw [one_div (n:ℝ),← exp_L (by omega),← exp_neg]
      exact g.trans (exp_le_exp.mpr (by linarith only [h]))
  apply (pow_le_pow_left₀ a b k).trans
  rw [show (1/4:ℝ) = 1/2*(1/2) by norm_num,mul_pow]
  exact mul_le_mul_of_nonneg_right v (by positivity)


lemma geo_small (o : LargeSize n) (hk : 2 ≤ k) (a : 0 ≤ r) (h : r ≤ 60*L n^9/n) :
    r^k ≤ 1/(n:ℝ)*(1/2:ℝ)^k := by
  have := o.size
  have hn : (0:ℝ)<n := by positivity
  have g : (2*r)^2 ≤ 1/(n:ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) (show 2*r ≤ 120*L n^9/n by rw [show (120:ℝ)*L n^9/n=2*(60*L n^9/n) by ring]; linarith) 2).trans
    field_simp
    have e : (14400:ℝ) ≤ L n := by linarith [o.high]
    linarith only [scales o (j:=19) (by decide),mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ L n^18)]
  have v : 2*r ≤ 1 := by
    have b : (1:ℝ)/n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast (show 1 ≤ n by omega))
    nlinarith
  calc
    _ = (2*r)^k*(1/2:ℝ)^k := by rw [← mul_pow];ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one (by positivity) v hk).trans g) (by positivity)

variable {U : Finset (Fin n)}

lemma small_entropy (o : LargeSize n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hg : Band n p) (h : (U.card:ℝ) ≤ 2*L n) :
    exp 1 ^ 3 * (n * U.card * p^2) ≤ 60*L n^9/n := by
  have := o.size
  have := o.positive
  have g := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) hp.1) hg.2 2
  have e := pow_le_pow_left₀ (by positivity)
    (show exp 1 ≤ 3 by linarith [exp_one_certificate.2]) 3
  apply (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (n:ℝ)*U.card*p^2)).trans
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul h g (sq_nonneg _) (by positivity),
    show 0 ≤ L n^9 by positivity]

lemma small_dense_base (o : LargeSize n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hg : Band n p) (h : 0 < U.card) (hw : (U.card:ℝ) ≤ 2*L n) :
    exp 1*n/U.card * (exp 1*(inside U).card / (2*(U.card:ℝ))*p)^2 ≤ 60*L n^9/n := by
  have a : (0:ℝ)<U.card := by exact_mod_cast h
  have e : exp 1 * (inside U).card / (2*(U.card:ℝ)) * p ≤ exp 1 * U.card*p := by
    apply mul_le_mul_of_nonneg_right _ hp.1
    rw [div_le_iff₀ (by positivity),inside_size]
    linarith only [mul_nonneg (exp_pos 1).le a.le,mul_nonneg (exp_pos 1).le (sq_nonneg (U.card:ℝ))]
  have := hp.1
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 2)
    (by positivity : 0 ≤ exp 1*n/U.card)).trans
  apply le_trans _ (small_entropy o hp hg hw)
  exact le_of_eq (by field_simp)

lemma small_dense_sets (o : LargeSize n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hg : Band n p) (h : 0 < U.card) (hw : (U.card:ℝ) ≤ 2*L n) :
    (n.choose U.card:ℝ) * prob (edges false n) p
      (fun u => 2*U.card ≤ (u ∩ inside U).card) ≤ (1/(n:ℝ))*(1/2:ℝ)^U.card := by
  by_cases c : 2 ≤ U.card
  case neg =>
    have d : (inside U).card = 0 := by rw [inside_card,Nat.choose_eq_zero_of_lt (by omega)]
    have v (u : Finset (Edge n)) : ¬ 2*U.card ≤ (u ∩ inside U).card := by
      have := card_le_card (inter_subset_right (s₁:=u) (s₂:=inside U))
      omega
    simp [prob,avg,ind,v]
  have a := (many_keys hp (inside_sub U) (2*U.card)).trans
    (choose_scaled (by omega) hp.1)
  rw [Nat.cast_mul,Nat.cast_ofNat,pow_mul] at a
  apply (mul_le_mul (choose_exp n U.card h) a (prob_bounds _ _ hp _).1 (by positivity)).trans
  rw [← mul_pow]
  exact geo_small o c (by positivity) (small_dense_base o hp hg h hw)

theorem thin_power (o : LargeSize n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hg : Band n p) (hr : tinyRate n ≤ 1/4) :
    prob (edges false n) p (fun u => ¬ThinSets u) ≤ (1/(n:ℝ)) := by
  apply geo_profile hp _ (fun U u => Tiny U ∧ 2*U.card ≤ (u ∩ inside U).card)
  · intro u _ hu
    unfold ThinSets at hu
    push Not at hu
    exact hu
  intro U hu
  rcases le_total (U.card:ℝ) (2*L n) with h|h
  · apply le_trans _ (small_dense_sets o hp hg hu h)
    exact mul_le_mul_of_nonneg_left (prob_mono _ _ hp fun _ _ v => v.2) (by positivity)
  · exact (tiny_fixed (by have := o.size; omega) o.positive hp hg hu).trans
      (geo_large o h (by rw [tinyRate];positivity) hr)

theorem image_power (o : LargeSize n) {h : ℕ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hg : Band n p) (hh : 2 ≤ h) (he : 32*exp 1*exp 1 ≤ h)
    (hc : 10*log (L n) ≤ h) (hr : imageRate n ≤ 1/4) :
    prob (edges false n) p (fun u => ¬ThinImage p h u) ≤ (1/(n:ℝ)) := by
  have r : 0 ≤ imageRate n := by unfold imageRate;positivity
  apply geo_profile hp _ (fun W u => W.card*p < 32 ∧ h*W.card ≤ (u ∩ inside W).card)
  · intro u _ hu
    unfold ThinImage at hu
    push Not at hu
    exact hu
  intro W hw
  rcases le_total (W.card:ℝ) (2*L n) with v|v
  · apply le_trans _ (small_dense_sets o hp hg hw v)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact prob_mono _ _ hp fun _ _ g => (Nat.mul_le_mul_right _ hh).trans g.2
  apply le_trans _ (geo_large o v r hr)
  by_cases hs : W.card*p < 32
  · have g := (many_keys hp (inside_sub W) (h*W.card)).trans
      (choose_scaled (Nat.mul_pos (by omega) hw) hp.1)
    rw [Nat.cast_mul,pow_mul] at g
    simp only [hs,true_and]
    apply (mul_le_mul (choose_exp n W.card hw) g (prob_bounds _ _ hp _).1 (by positivity)).trans
    rw [← mul_pow]
    have := hp.1
    exact pow_le_pow_left₀ (by positivity) (image_base hp hs hw hg o.positive (by omega) he hc) _
  · simp [hs,prob,avg,ind,pow_nonneg r]

end RT.Short
