module

public import RandomThresholds.ForbiddenPairs

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n B : ℕ} {f : Fin n → Fin n} {u v : Finset (Edge n)}

lemma large_forbidden (h : CliqueLimit (net false u) B) (hb : 1 ≤ B) (hn : 100*B ≤ n)
    (hk : n ≤ 8*(moved f).card) :
    n*(moved f).card ≤ 128*B*(forbidden f u).card := by
  have a := deficit_bound (pulled f u) (fun _ => net_loop _) (fun _ _ => net_symm _ _)
    hb (pull_clique h net_loop f) (moved f)
  have e := a.trans (Nat.mul_le_mul_left _ (forbidden_total f u (moved f)))
  have b : 8*B ≤ (moved f).card := by omega
  linarith only [e,Nat.mul_le_mul_right (moved f).card b,Nat.mul_le_mul_right (moved f).card hk]

lemma small_forbidden (h : DegreeLimit (net false u)) (hn : 100 ≤ n) (hk : 8*(moved f).card ≤ n) :
    n*(moved f).card ≤ 40*(forbidden f u).card := by
  have a (x : Fin n) : 3*n ≤ 40*(nonNbr (pulled f u) (fixed f) x).card := by
    have g : fixed f ⊆ nonNbr (pulled f u) (fixed f) x ∪ nbrs (net false u) (f x) := by
      intro y hy
      by_cases e : pulled f u x y
      · have e' : net false u (f x) y := by unfold pulled at e; rwa [mem_fixed.mp hy] at e
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e'⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hy,e⟩)
    have ct := (card_le_card g).trans (card_union_le _ _)
    have := fixed_moved f
    have := h (f x)
    omega
  have c : ∑ _x ∈ moved f, 3*n ≤ ∑ x ∈ moved f, 40*(nonNbr (pulled f u) (fixed f) x).card :=
    sum_le_sum fun i _ => a i
  rw [sum_const,smul_eq_mul,← mul_sum] at c
  linarith only [c,forbidden_total f u (fixed f),Nat.mul_le_mul_right (moved f).card hn]

lemma forbidden_count (h : CliqueLimit (net false u) B) (g : DegreeLimit (net false u))
    (hb : 1 ≤ B) (hn : 100*B ≤ n) (f : Fin n → Fin n) :
    n*(moved f).card ≤ 128*B*(forbidden f u).card := by
  rcases le_total n (8*(moved f).card) with hk|hk
  · exact large_forbidden h hb hn hk
  · exact (small_forbidden g (by omega) hk).trans (Nat.mul_le_mul_right _ (by omega))

lemma forbidden_disjoint (hi : Idempotent f)
    (hv : v ⊆ edges false n \ inside (fixed f)) (h : Pres (net false (u ∪ v)) f) :
    Disjoint v (forbidden f u) := by
  apply disjoint_left.mpr
  intro e he g
  have hs := (mem_sdiff.mp (hv he)).1
  have he' : net false (u ∪ v) e.1 e.2 :=
    ⟨edge_ne hs,by rw [edge_key hs]; exact mem_union_right _ he⟩
  have a := h he'
  apply (mem_filter.mp g).2
  refine ⟨a.1,(mem_union.mp a.2).resolve_right ?_⟩
  exact fun hm => (mem_sdiff.mp (hv hm)).2
    ((key_inside a.1).mpr ⟨mem_fixed.mpr (hi _),mem_fixed.mpr (hi _)⟩)

def RegularImage (B : ℕ) (u : Finset (Edge n)) :=
  CliqueLimit (net false u) B ∧ DegreeLimit (net false u)

theorem conditional_forbidden {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hb : 1 ≤ B) (hn : 100*B ≤ n) (hd : 384*(B:ℝ)*L n ≤ n*p)
    (hi : Idempotent f) (u : Finset (Edge n)) :
    prob (edges false n \ inside (fixed f)) p (fun v =>
      RegularImage B (u ∪ v) ∧ Pres (net false (u ∪ v)) f) ≤
    exp (-(2*L n+L n)*(moved f).card) := by
  have shrink (v : Finset (Edge n)) (h : RegularImage B (u ∪ v)) : RegularImage B u :=
    ⟨clique_restriction h.1 subset_union_left,degree_restriction h.2 subset_union_left⟩
  by_cases reg : RegularImage B u
  · have e : (n:ℝ)*(moved f).card ≤ 128*(B:ℝ)*(forbidden f u).card := by
      exact_mod_cast forbidden_count reg.1 reg.2 hb hn f
    apply le_trans (prob_mono _ _ hp (B := fun v => Disjoint v (forbidden f u))
      (fun _ hv h => forbidden_disjoint hi hv h.2))
    rw [prob_avoid _ _ (forbidden_sub _ _)]
    apply (pow_absent hp _).trans
    rw [exp_le_exp]
    have b : (0:ℝ)<B := by exact_mod_cast hb
    apply le_of_mul_le_mul_left _ b
    linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (moved f).card),
      mul_le_mul_of_nonneg_right e hp.1]
  · have e (v : Finset (Edge n)) : ¬ RegularImage B (u ∪ v) := fun h => reg (shrink v h)
    simp [prob,avg,ind,e,(exp_pos _).le]

theorem low_map_bound {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hb : 1 ≤ B) (hn : 100*B ≤ n) (hd : 384*(B:ℝ)*L n ≤ n*p) (hi : Idempotent f) :
    prob (edges false n) p (fun w => RegularImage B w ∧ Pres (net false w) f) ≤
    exp (-(2*L n+L n)*(moved f).card) := by
  unfold prob
  rw [avg_split p (inside_sub (fixed f)),← avg_const (inside (fixed f)) p
    (exp (-(2*L n+L n)*(moved f).card))]
  exact avg_mono _ _ hp fun u _ => conditional_forbidden hp hb hn hd hi u
end RT
