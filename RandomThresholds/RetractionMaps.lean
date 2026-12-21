module

public import RandomThresholds.GraphReduction

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ}

def moved (f : Fin n → Fin n) := univ.filter fun x => f x ≠ x
def fixed (f : Fin n → Fin n) := univ.filter fun x => f x = x
def targets (f : Fin n → Fin n) := (moved f).image f
def fiber (f : Fin n → Fin n) (y : Fin n) := univ.filter fun x => f x = y
def maps (n k : ℕ) := univ.filter fun f : Fin n → Fin n => (moved f).card = k

lemma mem_moved {f : Fin n → Fin n} {x : Fin n} : x ∈ moved f ↔ f x ≠ x := by simp [moved]
lemma mem_fixed {f : Fin n → Fin n} {x : Fin n} : x ∈ fixed f ↔ f x = x := by simp [fixed]
lemma fixed_moved (f : Fin n → Fin n) : (fixed f).card + (moved f).card = n := by
  simpa [fixed,moved] using card_filter_add_card_filter_not (s := univ) (fun x => f x = x)
lemma moved_zero {f : Fin n → Fin n} : (moved f).card = 0 ↔ f = id := by
  simp [card_eq_zero,eq_empty_iff_forall_notMem,mem_moved,funext_iff]

theorem count_maps (n k : ℕ) : (maps n k).card ≤ (n^k)^2 := by
  let S := powersetCard k (univ : Finset (Fin n))
  let P := fun U : Finset (Fin n) =>
    (univ : Finset ({x : Fin n // x ∈ U} → Fin n)).image
      (fun g => fun x => if hx : x ∈ U then g ⟨x,hx⟩ else x)
  have sub : maps n k ⊆ S.biUnion P := by
    intro f h
    have eq := (mem_filter.mp h).2
    refine mem_biUnion.mpr ⟨moved f,mem_powersetCard.mpr ⟨subset_univ _,eq⟩,
      mem_image.mpr ⟨fun x => f x.val,mem_univ _,?_⟩⟩
    funext x
    by_cases e : f x = x <;> simp [mem_moved,e]
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ U ∈ S, (P U).card := card_biUnion_le
    _ ≤ ∑ _U ∈ S, n^k := by
      refine sum_le_sum fun U hU => card_image_le.trans ?_
      simp [(mem_powersetCard.mp hU).2]
    _ = n.choose k * n^k := by simp [S]
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

theorem map_union_bound (hn : 1 < n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (B : Finset (Edge n) → Prop) (f : (Fin n → Fin n) → Finset (Edge n) → Prop)
    (witness : ∀ u, u ⊆ edges false n → B u → ∃ σ, σ ≠ id ∧ f σ u)
    {δ : ℝ} (hd : 0 < δ)
    (bound : ∀ σ, σ ≠ id → prob (edges false n) p (f σ) ≤
      exp (-(2*L n+δ)*(moved σ).card)) :
    prob (edges false n) p B ≤ exp (-δ) / (1-exp (-δ)) := by
  let Y := fun (k : ℕ) (u : Finset (Edge n)) => ∃ σ ∈ maps n (k+1), f σ u
  have cov : prob (edges false n) p B ≤ prob (edges false n) p (fun u => ∃ k ∈ range n, Y k u) := by
    apply prob_mono _ _ hp
    intro u hu hb
    obtain ⟨σ,hne,hf⟩ := witness u hu hb
    have le : (moved σ).card ≤ n := by simpa using card_le_univ (moved σ)
    have pos : (moved σ).card ≠ 0 := fun e => hne (moved_zero.mp e)
    exact ⟨(moved σ).card-1,mem_range.mpr (by omega),σ,mem_filter.mpr ⟨mem_univ _,by omega⟩,hf⟩
  apply cov.trans
  apply (prob_union_le _ _ hp _ Y).trans
  apply le_trans _ (geom_upper (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos hd)) n)
  apply sum_le_sum
  intro k _
  have up : prob (edges false n) p (Y k) ≤ (maps n (k+1)).card *
      exp (-(2*L n+δ)*(↑(k+1:ℕ):ℝ)) := by
    apply cover_bound _ hp _ _ f _ (fun _ _ h => h)
    intro σ h
    have e := (mem_filter.mp h).2
    have ne : σ ≠ id := fun eq => by
      have := moved_zero.mpr eq
      omega
    rw [← e]
    exact bound σ ne
  apply up.trans
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (count_maps n (k+1)))
    (exp_pos _).le).trans
  rw [Nat.cast_pow,Nat.cast_pow]
  have eq : (n:ℝ)^(k+1) = exp ((↑(k+1:ℕ):ℝ)*L n) := by
    rw [exp_nat_mul,L,exp_log (by positivity)]
  rw [eq,sq,← exp_add,← exp_add,← exp_nat_mul]
  exact exp_le_exp.mpr (by linarith)

end RT
