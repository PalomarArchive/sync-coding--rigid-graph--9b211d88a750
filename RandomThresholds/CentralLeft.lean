module

public import RandomThresholds.ForbiddenCount

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n B : ℕ} {p : ℝ}

lemma complement_hits (u : Finset (Edge n)) (i : Fin n) :
    hits false (edges false n \ u) i + hits false u i = n-1 := by
  have e : (edges false n \ u) ∩ star false i = star false i \ (u ∩ star false i) := by
    ext x
    rw [mem_inter,Finset.mem_sdiff,Finset.mem_sdiff,mem_inter]
    have g : x ∈ star false i → x ∈ edges false n := fun hx => star_sub false i hx
    grind
  rw [hits,hits,e,card_sdiff_of_subset inter_subset_right,
    Nat.sub_add_cancel (card_le_card inter_subset_right),star_card]
  simp [b]

lemma failure_degree (hp : p ∈ Set.Icc (0:ℝ) 1) (half : p ≤ 1/2) :
    prob (edges false n) p (fun u => ¬ DegreeLimit (net false u)) ≤
      n * exp (2-(n:ℝ)/20) := by
  have hq : 1-p ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩
  let A := fun i (u : Finset (Edge n)) => hits false u i < n/5+1
  have h (i : Fin n) : prob (edges false n) (1-p) (A i) ≤ exp (2-(n:ℝ)/20) := by
    apply (few_keys hq (star_sub false i) (n/5+1)).trans
    rw [exp_le_exp,star_card]
    simp only [b,Bool.false_eq_true,ite_false,one_mul,Nat.cast_add,Nat.cast_one]
    have e₁ : 5*(↑(n/5:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 5
    have e₂ : (n:ℝ) ≤ ↑(n-1:ℕ)+1 := by exact_mod_cast (by omega : n ≤ n-1+1)
    linarith only [e₁,e₂,mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) (n-1))]
  have g := cover_bound (edges false n) hp (univ : Finset (Fin n))
    (fun u => ¬ DegreeLimit (net false u)) (fun i u => A i (edges false n \ u))
    (exp (2-(n:ℝ)/20)) (by
      intro u _ he
      unfold DegreeLimit at he
      push Not at he
      obtain ⟨i,hi⟩ := he
      rw [nbrs_hits] at hi
      refine ⟨i,mem_univ _,?_⟩
      unfold A
      have a := complement_hits u i
      omega) (by
        intro i _
        rw [prob_compl _ _ (A i)]
        exact h i)
  simpa only [card_univ,Fintype.card_fin] using g

def degreeError (n : ℕ) := (n:ℝ) * exp (2-(n:ℝ)/20)

lemma degreeError_zero : Tendsto degreeError atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0:ℝ)<20))).const_mul
      (20*exp 2)
  rw [mul_zero] at h
  exact h.congr' (Eventually.of_forall fun n => by
    simp only [degreeError,Function.comp_apply,pow_one,sub_eq_add_neg,exp_add];ring)

theorem central_left_bound (hp : p ∈ Set.Icc (0:ℝ) 1) (half : p ≤ 1/2)
    (hn : 1 < n) (hl : 1 ≤ L n) (hb : 1 ≤ cliqueCap n)
    (hc : 100*cliqueCap n ≤ n) (hd : 384*(cliqueCap n:ℝ)*L n ≤ n*p) :
    1-(exp (-L n)+degreeError n+geoError n) ≤ law false n p Core := by
  apply core_failure_bound hp (RegularImage (cliqueCap n))
  · apply le_trans _ (add_le_add (clique_cap_tail hp half (by omega) hl) (failure_degree hp half))
    unfold law
    apply le_trans _ (prob_or_le _ hp _ _)
    exact prob_mono _ _ hp fun _ _ h => not_and_or.mp h
  · exact retraction_bound hn hl hp _ (fun _ hi _ => low_map_bound hp hb hc hd hi)

lemma central_left_condition (a : ℝ) (ha : 1 ≤ a) (l : ℝ) (hl : 1 ≤ l) :
    384*a*l ≤ 1000*a^2*l := by
  have h : a ≤ a^2 := by nlinarith
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  linarith

def centralError (n : ℕ) := exp (-L n)+degreeError n+geoError n

lemma centralError_zero : Tendsto centralError atTop (𝓝 0) := by
  have e := ((tendsto_exp_neg_atTop_nhds_zero.comp log_top).add degreeError_zero).add geoError_zero
  rw [add_zero,add_zero] at e
  exact e

theorem central_graph_bound (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hn : 1 < n) (hl : 1 ≤ L n) (hb : 1 ≤ (cliqueCap n:ℝ))
    (hc : 100*(cliqueCap n:ℝ) ≤ n) (hd : 1000*(cliqueCap n:ℝ)^2*L n ≤ n*min p (1-p)) :
    1-centralError n ≤ law false n p Core := by
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)] at hd
  obtain ⟨l,r⟩ := le_min_iff.mp hd
  rcases le_total p (1/2) with h|h
  · exact central_left_bound hp h hn hl (by exact_mod_cast hb) (by exact_mod_cast hc)
      ((central_left_condition _ hb _ hl).trans l)
  · apply le_trans _ (central_right_bound hp h hn hl hb hc (by
      apply le_trans _ r
      have : 0 ≤ L n := by linarith
      gcongr;norm_num))
    have e : 0 ≤ degreeError n := by unfold degreeError; positivity
    unfold centralError
    linarith only [e]

theorem central_graph_core {q : ℕ → ℝ} (hp : Valid q)
    (h : ∀ᶠ n in atTop, L n^4 ≤ z q n) :
    Tendsto (fun n => law false n (q n) Core) atTop (𝓝 1) := by
  have e := (tendsto_const_nhds (x := (1:ℝ))).sub centralError_zero
  rw [sub_zero] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' e tendsto_const_nhds ?_
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).2)
  filter_upwards [central_numbers,h] with n a b
  obtain ⟨hn,hl,hb,hc,hd⟩ := a
  exact central_graph_bound (hp.closed n) hn hl hb hc (hd.trans b)
end RT
