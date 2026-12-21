module

public import RandomThresholds.Obstructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace RT

variable {E : Type*} (s : Finset E) (p : ℝ)

def wt (t : Finset E) := p^t.card * (1-p)^(s.card-t.card)
def avg (f : Finset E → ℝ) := ∑ t ∈ s.powerset, wt s p t * f t
def ind (P : Prop) : ℝ := if P then 1 else 0
def prob (A : Finset E → Prop) := avg s p (fun t => ind (A t))

lemma weight_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) (t : Finset E) :
    0 ≤ wt s p t :=
  mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)

lemma norm_wt : ∑ t ∈ s.powerset, wt s p t = 1 := by
  unfold wt
  rw [sum_pow_mul_eq_add_pow]
  simp

@[simp] lemma avg_const (c : ℝ) : avg s p (fun _ => c) = c := by
  rw [avg, ← sum_mul, norm_wt, one_mul]

lemma avg_mono (hp : p ∈ Set.Icc (0:ℝ) 1) {f g : Finset E → ℝ}
    (h : ∀ t, t ⊆ s → f t ≤ g t) : avg s p f ≤ avg s p g :=
  sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (h t (mem_powerset.mp ht))
    (weight_nonneg s p hp t)

lemma prob_mono (hp : p ∈ Set.Icc (0:ℝ) 1) {A B : Finset E → Prop}
    (h : ∀ t, t ⊆ s → A t → B t) : prob s p A ≤ prob s p B := by
  apply avg_mono s p hp
  intro t ht
  by_cases a : A t
  · simp [a,h t ht a,ind]
  · simp [a,ind]; split <;> norm_num

lemma prob_bounds (hp : p ∈ Set.Icc (0:ℝ) 1) (A : Finset E → Prop) :
    prob s p A ∈ Set.Icc (0:ℝ) 1 := by
  have b : prob s p (fun _ => False) ≤ prob s p A := prob_mono s p hp (by simp)
  have c : prob s p A ≤ prob s p (fun _ => True) := prob_mono s p hp (by simp)
  simp only [prob,ind,ite_false,ite_true,avg_const] at b c
  exact ⟨b,c⟩

lemma prob_congr {A B : Finset E → Prop} (h : ∀ t, t ⊆ s → (A t ↔ B t)) :
    prob s p A = prob s p B := by
  apply sum_congr rfl
  intro t ht
  simp only [h t (mem_powerset.mp ht)]

lemma prob_not (A : Finset E → Prop) :
    prob s p (fun t => ¬A t) = 1 - prob s p A := by
  unfold prob avg
  rw [← norm_wt s p, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  by_cases h : A t <;> simp [h,ind]

lemma prob_and_ge (hp : p ∈ Set.Icc (0:ℝ) 1) (A B : Finset E → Prop) :
    prob s p A + prob s p B - 1 ≤ prob s p (fun t => A t ∧ B t) := by
  unfold prob avg
  rw [← norm_wt s p, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro t _
  have h := weight_nonneg s p hp t
  by_cases a : A t <;> by_cases b : B t <;> simp [a,b,ind]; linarith

lemma prob_union_le (hp : p ∈ Set.Icc (0:ℝ) 1) {I : Type*} (S : Finset I)
    (A : I → Finset E → Prop) :
    prob s p (fun t => ∃ i ∈ S, A i t) ≤ ∑ i ∈ S, prob s p (A i) := by
  unfold prob avg
  rw [sum_comm (s := S)]
  apply sum_le_sum
  intro t _
  have hw := weight_nonneg s p hp t
  have nn (i : I) (_ : i ∈ S) : 0 ≤ wt s p t * ind (A i t) := by
    unfold ind; split <;> simp [hw]
  by_cases h : ∃ i ∈ S, A i t
  · have h' := h
    obtain ⟨i,hi,hai⟩ := h'
    simpa [ind,h,hai] using single_le_sum nn hi
  · simpa [ind,h] using sum_nonneg nn

lemma prob_atom {t : Finset E} (ht : t ⊆ s) :
    prob s p (fun u => u = t) = wt s p t := by
  simp [prob,avg,ind, ht]

variable [DecidableEq E]

lemma prob_compl (A : Finset E → Prop) :
    prob s p (fun t => A (s \ t)) = prob s (1-p) A := by
  apply sum_bij' (fun t _ => s \ t) (fun t _ => s \ t)
  · exact fun t _ => mem_powerset.mpr sdiff_subset
  · exact fun t _ => mem_powerset.mpr sdiff_subset
  · exact fun t ht => Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht)
  · exact fun t ht => Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht)
  intro t ht
  have h := mem_powerset.mp ht
  simp only [wt,card_sdiff_of_subset h, sub_sub_cancel,Nat.sub_sub_self (card_le_card h)]
  rw [mul_comm (p^_)]

lemma prob_avoid {T : Finset E} (h : T ⊆ s) :
    prob s p (fun t => Disjoint t T) = (1-p)^T.card := by
  have he : s.powerset.filter (fun t => Disjoint t T) = (s \ T).powerset := by
    ext t
    simp only [mem_filter,mem_powerset,Finset.subset_iff,Finset.disjoint_left,mem_sdiff]
    grind
  unfold prob avg ind
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,he]
  calc
    _ = ∑ t ∈ (s \ T).powerset, wt (s \ T) p t * (1-p)^T.card := by
      apply sum_congr rfl
      intro t ht
      have hl := card_le_card (mem_powerset.mp ht)
      have h1 := card_le_card h
      have ha : s.card-t.card = ((s \ T).card-t.card)+T.card := by
        rw [card_sdiff_of_subset h] at hl ⊢
        omega
      rw [wt,ha,pow_add,← mul_assoc]; rfl
    _ = _ := by rw [← sum_mul, norm_wt,one_mul]

lemma prob_require {T : Finset E} (h : T ⊆ s) :
    prob s p (fun t => T ⊆ t) = p^T.card := by
  have eq : 1-(1-p)=p := sub_sub_cancel _ _
  calc
    _ = prob s p (fun t => Disjoint (s \ t) T) := by
      apply prob_congr
      intro t _
      simp only [disjoint_left,mem_sdiff,Finset.subset_iff] at *
      grind
    _ = _ := by rw [prob_compl s p (fun t => Disjoint t T),prob_avoid _ _ h,eq]

abbrev Edge (n : ℕ) := Fin n × Fin n

def edges (directed : Bool) (n : ℕ) : Finset (Edge n) :=
  univ.filter fun e => if directed then e.1 ≠ e.2 else e.1 < e.2

def key {n : ℕ} (dir : Bool) (a b : Fin n) : Edge n :=
  if dir then (a,b) else (min a b,max a b)

def net {n : ℕ} (dir : Bool) (t : Finset (Edge n)) : Network (Fin n) :=
  fun a b => a ≠ b ∧ key dir a b ∈ t

variable {n : ℕ} {dir : Bool} {t : Finset (Edge n)}
lemma net_loop : Loopless (net dir t) := fun _ e => e.1 rfl
lemma net_symm (a b : Fin n) : net false t a b → net false t b a := by
  simp [net,key,min_comm b a,max_comm b a,ne_comm]
lemma key_mem (d : Bool) {a b : Fin n} (h : a ≠ b) : key d a b ∈ edges d n := by
  cases d <;> rcases lt_or_gt_of_ne h with e|e <;>
    simp [edges,key,h,e,e.le]
lemma net_full (d : Bool) : Complete (net d (edges d n)) := fun _ _ e => ⟨e,key_mem d e⟩
lemma net_comp (d : Bool) (u : Finset (Edge n)) :
    net d (edges d n \ u) = Comp (net d u) := by
  funext a b
  by_cases h : a = b
  · simp [net,Comp,h]
  · simp [net,Comp,h,key_mem d h]

lemma edges_D (n : ℕ) : (edges true n).card = n*(n-1) := by
  have e : edges true n = univ.biUnion (fun i : Fin n => ({i} : Finset _) ×ˢ (univ.erase i)) := by
    ext ⟨x,y⟩
    simp [edges,ne_comm]
  rw [e,card_biUnion]
  · simp [card_erase_of_mem]
  · intro i hi j hj ne
    simp [Finset.disjoint_left]
    grind

lemma edges_G (n : ℕ) : (edges false n).card = n.choose 2 := by
  have e : edges false n = univ.biUnion (fun j : Fin n => Iio j ×ˢ ({j} : Finset _)) := by
    ext ⟨x,y⟩
    simp [edges]
  rw [e,card_biUnion]
  · simp only [card_product,Fin.card_Iio,card_singleton,mul_one]
    exact (Fin.sum_univ_eq_sum_range (fun i => i) n).trans
      ((sum_range_id n).trans (Nat.choose_two_right n).symm)
  · intro i hi j hj ne
    simp [Finset.disjoint_left]
    grind

def law (d : Bool) (n : ℕ) (p : ℝ) (P : Network (Fin n) → Prop) :=
  prob (edges d n) p (fun t => P (net d t))

lemma law_comp (d : Bool) (P : Network (Fin n) → Prop) :
    law d n p (fun R => P (Comp R)) = law d n (1-p) P := by
  unfold law
  simp_rw [← net_comp]
  exact prob_compl _ _ (fun t => P (net d t))

lemma law_asym_flip (d : Bool) :
    law d n p Asym = law d n (1-p) Asym := by
  rw [← law_comp]
  exact prob_congr _ _ (fun _ _ => (asym_comp net_loop).symm)

end RT
