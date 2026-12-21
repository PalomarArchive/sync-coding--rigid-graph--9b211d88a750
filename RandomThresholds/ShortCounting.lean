module

public import RandomThresholds.ShortOverlap

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}


variable {a : Frame n} {sq : Bool} {u : Finset (Edge n)} {V : Finset (Fin n)}
  {k : ℕ}

def Many (a : Frame n) (sq : Bool) (u : Finset (Edge n)) :=
  a.On sq u ∧ ∃ d : Frame n, d.Valid sq ∧ d.On sq u ∧ a ≠ d

def faulty (V : Finset (Fin n)) (u : Finset (Edge n)) :=
  ∃ T ∈ V.powerset, pattern V T u

lemma many_cover (v : a.Valid sq) (e : Many a sq u) :
    ∃ k ∈ range 9, ∃ V ∈ powersetCard k (univ : Finset (Fin n)), a ∈ frames V sq ∧ faulty V u := by
  obtain ⟨i,d,w,j,ne⟩ := e
  let V := a.verts ∪ d.verts
  have c : V.card ≤ 8 := by
    apply (card_union_le _ _).trans
    rw [valid_size v,valid_size w]
    cases sq <;> decide
  have t : ({a.root,d.root} : Finset (Fin n)) ⊆ V := by
    simp [V,insert_subset_iff,Frame.verts]
  exact ⟨V.card,mem_range.mpr (by omega),V,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
    frame_mem.mpr ⟨v,subset_union_left⟩,_,mem_powerset.mpr t,overlap_pattern v i w j ne⟩

lemma Window.faults (h : Window n C w p) (hk : k ≤ 8) :
    ∑ V ∈ powersetCard k (univ : Finset (Fin n)), prob (edges false n) p (faulty V) ≤
      256/n := by
  have hn := h.big.size
  have pos : (0:ℝ)<(n:ℝ)^k := by positivity
  let S := powersetCard k (univ : Finset (Fin n))
  have a : ∑ V ∈ S, prob (edges false n) p (faulty V) ≤ ∑ _V ∈ S, 256*((1/(n:ℝ))/n^k) := by
    apply sum_le_sum
    intro V hV
    have e := (mem_powersetCard.mp hV).2
    have r : V.card ≤ 8 := e.le.trans hk
    have c : (V.powerset.card:ℝ) ≤ 256 := by
      rw [card_powerset]
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) r).trans (by decide : 2^8 ≤ 256)
    apply le_trans _ (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ (1/(n:ℝ))/n^k))
    apply cover_bound _ h.unit _ _ (pattern V) _ (fun _ _ g => g)
    intro T hT
    rw [le_div_iff₀ pos,mul_comm,← e]
    exact (pattern_bound (by omega) (by linarith [h.big.high]) h.unit h.lo h.band.2 r
      (mem_powerset.mp hT)).trans (local_cost h.big)
  have c : (S.card:ℝ) ≤ n^k := by
    rw [show S.card = n.choose k by simp [S]]
    exact_mod_cast Nat.choose_le_pow n k
  rw [sum_const,nsmul_eq_mul] at a
  apply a.trans
  apply (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 256*((1/(n:ℝ))/n^k))).trans
  exact le_of_eq (by field_simp)

lemma Window.many (h : Window n C w p) (sq : Bool) :
    ∑ a ∈ frames (univ : Finset (Fin n)) sq, prob (edges false n) p (Many a sq) ≤
      3096576/n := by
  let F := frames (univ : Finset (Fin n)) sq
  let S := fun k => powersetCard k (univ : Finset (Fin n))
  let A := fun a V (u : Finset (Edge n)) => a ∈ frames V sq ∧ faulty V u
  have upper (a) (ha : a ∈ F) :
      prob (edges false n) p (Many a sq) ≤
        ∑ k ∈ range 9, ∑ V ∈ S k, prob (edges false n) p (A a V) := by
    apply le_trans _ ((prob_union_le _ _ h.unit (range 9)
      (fun k u => ∃ V ∈ S k, A a V u)).trans (sum_le_sum fun k _ => prob_union_le _ _ h.unit _ _))
    exact prob_mono _ _ h.unit fun _ _ => many_cover (frame_univ.mp ha)
  apply (sum_le_sum upper).trans
  rw [sum_comm]
  have r : (3096576:ℝ)/n = ∑ _k ∈ range 9, 1344*(256/(n:ℝ)) := by
    rw [sum_const,card_range,nsmul_eq_mul];push_cast;ring
  rw [r]
  apply sum_le_sum
  intro k hk
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.faults (show k ≤ 8 by
    rw [mem_range] at hk;omega)) (by norm_num : (0:ℝ) ≤ 1344))
  rw [mul_sum]
  apply sum_le_sum
  intro V hV
  have d : frames V sq ⊆ F := fun _ g => frame_univ.mpr (frame_mem.mp g).1
  rw [← sum_subset d (by
    intro a _ g
    simp [prob,avg,A,g,ind])]
  have c : ((frames V sq).card:ℝ) ≤ 1344 := by
    exact_mod_cast frame_bound (show V.card ≤ 8 by
      rw [(mem_powersetCard.mp hV).2];have := mem_range.mp hk;omega) sq
  apply le_trans _ (mul_le_mul_of_nonneg_right c (prob_bounds _ _ h.unit _).1)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => prob_mono _ _ h.unit fun _ _ e => e.2

end RT.Short
