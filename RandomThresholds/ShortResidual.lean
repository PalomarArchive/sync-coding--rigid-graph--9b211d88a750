module

public import RandomThresholds.ShortBlock

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}


def LargeMap (sq : Bool) (u : Finset (Edge n)) :=
  if sq then ∃ f, Proper (net false u) f ∧ ¬Tiny (moved f)
  else ∃ f, Proper (Comp (net false u)) f ∧ ¬Tiny (active f)

def Remainder (sq : Bool) (u : Finset (Edge n)) :=
  Test sq u ∧ ¬ Witness sq u ∧ ¬ IsCore sq u

lemma exponential (o : LargeSize n) : exp (-(n:ℝ)) ≤ 1/n := by
  have := o.size
  rw [one_div,exp_neg,inv_le_inv₀ (exp_pos _) (by positivity)]
  linarith [add_one_le_exp (n:ℝ)]

theorem Window.large_map (z : Window n C w p) (sq : Bool) :
    prob (edges false n) p (fun u => Safe u ∧ LargeMap sq u) ≤ 4/n := by
  have o := z.big
  have hn := o.size
  have hp := z.unit
  have h := z.band
  cases sq
  · apply le_trans _ ((block_tail o hp h (denseBlock n)).trans (by gcongr; norm_num : 1/(n:ℝ) ≤ 4/n))
    apply prob_mono _ _ hp
    rintro u _ ⟨a,hu⟩
    change ∃ f, Proper (Comp (net false u)) f ∧ ¬Tiny (active f) at hu
    obtain ⟨f,hf,b⟩ := hu
    exact dense_block_witness (by omega) a hf b
  have hh : (2:ℝ) ≤ colorParam n := by linarith only [color_lower n,o.ll]
  have he : 32*exp 1*exp 1 ≤ colorParam n := by
    have e := pow_le_pow_left₀ (exp_pos 1).le (show exp 1 ≤ 11/4 by linarith [exp_one_lt_d9]) 2
    linarith only [color_lower n,o.ll,e]
  have c : 2 ≤ colorParam n := by exact_mod_cast hh
  have v := image_power o hp h c he (color_lower n) o.image_rate
  have j := (independent_bound hp (by omega) (show 1 ≤ colorParam n by omega)
    (o.color.trans h.1)).trans (exponential o)
  have g := (cut_failure_bound n hp).trans (exponential o)
  have b := block_tail o hp h (sparseBlock n)
  have t := (prob_or_le _ hp _ _).trans (add_le_add v j)
  have k := (prob_or_le _ hp _ _).trans (add_le_add g t)
  have q := (prob_or_le _ hp _ _).trans (add_le_add b k)
  apply le_trans _ (q.trans_eq (by ring))
  apply prob_mono _ _ hp
  rintro u _ ⟨a,hu⟩
  change ∃ f, Proper (net false u) f ∧ ¬Tiny (moved f) at hu
  obtain ⟨f,hf,r⟩ := hu
  refine or_iff_not_imp_left.mpr fun m => or_iff_not_imp_left.mpr fun l =>
    or_iff_not_imp_left.mpr fun y => ?_
  exact small_image_independent (not_not.mp y) hp.1 (by omega) hf (sparse_image_small a hf r m l)

theorem Window.remainder (z : Window n C w p) (sq : Bool) :
    prob (edges false n) p (Remainder sq) ≤ 2309/n := by
  have a := thin_power z.big z.unit z.band z.big.tiny_rate
  have b := (prob_or_le _ z.unit _ _).trans (add_le_add a (z.large_map sq))
  have c := (prob_or_le _ z.unit _ _).trans (add_le_add z.safe b)
  apply le_trans _ (c.trans_eq (by ring))
  apply prob_mono _ _ z.unit
  rintro u _ ⟨t,g,h⟩
  by_cases i : Safe u
  · by_cases j : ThinSets u
    · refine Or.inr (Or.inr ⟨i,?_⟩)
      cases sq
      · change ¬Core (Comp (net false u)) at h
        obtain ⟨f,hf⟩ := not_not.mp (mt core_iff_no_retraction.mpr h)
        exact ⟨f,hf,fun a => g (dense_witness i j hf a t)⟩
      · change ¬Core (net false u) at h
        obtain ⟨f,hf⟩ := not_not.mp (mt core_iff_no_retraction.mpr h)
        exact ⟨f,hf,fun a => g (sparse_witness i j hf a t)⟩
    exact Or.inr (Or.inl j)
  exact Or.inl i

def theta (sq : Bool) (n : ℕ) (p : ℝ) :=
  if sq then lowMean false n p else leafMean false n p

theorem Window.test (z : Window n C w p) (sq : Bool) :
    |prob (edges false n) p (Test sq) - exp (-theta sq n p)| ≤ 90*cap C^2*(L n/n) := by
  have := z.big.size
  cases sq
  · have e := leaf_tv false (by omega : 2 ≤ n) z.unit (fun i => i = 0)
    rw [poissonEvent_zero] at e
    exact e.trans z.star
  · exact (twoPlus_error false (by omega) z.unit).trans z.star

lemma law_eq (sq : Bool) (n : ℕ) (p : ℝ) :
    law false n (if sq then p else 1-p) Core = prob (edges false n) p (IsCore sq) := by
  cases sq
  · simp only [law,Bool.false_eq_true,ite_false,← prob_compl]
    apply prob_congr
    intro u _
    rw [net_comp]
    rfl
  · rfl

lemma decomposition (hn : 3 ≤ n) (sq : Bool) (p : ℝ) :
    prob (edges false n) p (Test sq) =
    law false n (if sq then p else 1-p) Core +
    prob (edges false n) p (fun u => Witness sq u ∧ Test sq u) +
    prob (edges false n) p (Remainder sq) := by
  rw [law_eq]
  unfold prob avg
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  by_cases a : IsCore sq u
  · have b : ¬ Witness sq u := fun w => witness_not_core w a
    simp [ind,Remainder,a,b,test_core hn a]
  by_cases b : Witness sq u <;> simp [ind,Remainder,a,b]

end RT.Short
