module

public import RandomThresholds.ShortCondition

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}


variable {sq : Bool} {a : Frame n}

def jointSum (sq : Bool) (n : ℕ) (p : ℝ) :=
  ∑ a ∈ frames (univ : Finset (Fin n)) sq,
    prob (edges false n) p (fun u => a.On sq u ∧ Test sq u)

lemma unique_sum (hp : p ∈ Set.Icc (0:ℝ) 1) (sq : Bool) :
    ∑ a ∈ frames (univ : Finset (Fin n)) sq,
      prob (edges false n) p (fun u => (a.On sq u ∧ Test sq u) ∧ ¬ Many a sq u) ≤
      prob (edges false n) p (fun u => Witness sq u ∧ Test sq u) := by
  unfold prob
  rw [← avg_sum]
  apply avg_mono _ _ hp
  intro u _
  by_cases h : ∃ a : Frame n, a.Valid sq ∧ (a.On sq u ∧ Test sq u) ∧ ¬Many a sq u
  · obtain ⟨a,v,⟨g,t⟩,r⟩ := h
    have q : Witness sq u := ⟨a,v,g⟩
    rw [sum_eq_single_of_mem a (frame_univ.mpr v)]
    · simp [ind,q,g,t,r]
    intro d hd ne
    have b : ¬ d.On sq u := fun e => r ⟨g,d,frame_univ.mp hd,e,ne.symm⟩
    simp [ind,b]
  rw [sum_eq_zero]
  · exact (ind_unit _).1
  intro a ha
  have r := not_exists.mp h a
  have v := frame_univ.mp ha
  simp only [ind,ite_eq_right_iff,one_ne_zero,imp_false]
  exact fun b => r ⟨v,b⟩

lemma Window.union_diff (h : Window n C w p) (sq : Bool) :
    |prob (edges false n) p (fun u => Witness sq u ∧ Test sq u)-jointSum sq n p| ≤
      3096576/n := by
  have i := prob_union_le (edges false n) p h.unit (frames (univ : Finset (Fin n)) sq)
    (fun a u => a.On sq u ∧ Test sq u)
  have l : prob (edges false n) p (fun u => Witness sq u ∧ Test sq u) ≤ jointSum sq n p := by
    apply le_trans _ i
    apply prob_mono _ _ h.unit
    rintro u _ ⟨⟨a,v,g⟩,t⟩
    exact ⟨a,frame_univ.mpr v,g,t⟩
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l),sub_le_iff_le_add',jointSum]
  apply le_trans _ (add_le_add (unique_sum h.unit sq) (h.many sq))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a _
  apply le_trans _ (prob_or_le _ h.unit _ _)
  exact prob_mono _ _ h.unit fun _ _ b => or_iff_not_imp_right.mpr fun c => ⟨b,c⟩

lemma nu_nonneg (sq : Bool) (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) : 0 ≤ nu sq n p := by
  have := hp.1
  have := sub_nonneg.mpr hp.2
  unfold nu
  positivity

lemma Window.joint_bound (h : Window n C w p) (sq : Bool) :
    |jointSum sq n p - nu sq n p * prob (edges false n) p (Test sq)| ≤
      nu sq n p * (18*cap C*(L n/n)) := by
  have := h.big.size
  rw [jointSum,← mean_count (by omega),sum_mul,sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro a ha
  have v := frame_univ.mp ha
  rw [on_joint v,← mul_sub,abs_mul,abs_of_nonneg (prob_bounds _ _ h.unit _).1]
  exact mul_le_mul_of_nonneg_left (h.away v) (prob_bounds _ _ h.unit _).1

lemma Window.nu_le (h : Window n C w p) (sq : Bool) :
    nu sq n p ≤ 8*cap C*(L n^(length sq-1)/n) := by
  have hl := h.big.positive
  have := h.big.size
  have := h.unit.1
  have := sub_nonneg.mpr h.unit.2
  have := cap_pos C
  let k := length sq
  have a : (n.descFactorial k:ℝ) ≤ (n:ℝ)^k := by exact_mod_cast Nat.descFactorial_le_pow n k
  calc
    _ ≤ ((n:ℝ)^k/2*p^k)*(cap C/(n*L n)) := by
      unfold nu
      gcongr
      exact h.power (by decide)
    _ = ((n:ℝ)*p)^k/2*(cap C/(n*L n)) := by rw [mul_pow];ring
    _ ≤ (2*L n)^k/2*(cap C/(n*L n)) := by gcongr ?_ ^ k / _ * _; exact h.hi
    _ ≤ _ := by
      cases sq <;> norm_num [k,length] <;> field_simp <;> norm_num

end RT.Short
