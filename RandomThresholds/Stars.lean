module

public import RandomThresholds.Bounds

@[expose] public section

noncomputable section
namespace RT
open Finset Real
variable {n : ℕ} {p : ℝ}

def b (d : Bool) : ℕ := if d then 2 else 1
def star (d : Bool) (a : Fin n) :=
  (edges d n).filter fun e => e.1 = a ∨ e.2 = a

lemma star_sub (d : Bool) (a : Fin n) : star d a ⊆ edges d n := filter_subset _ _

lemma star_card (d : Bool) (a : Fin n) : (star d a).card = b d * (n-1) := by
  let s := univ.erase a
  have cs : s.card = n-1 := by simp [s,card_erase_of_mem]
  cases d
  · have eq : star false a = s.image (key false a) := by
      ext ⟨u,v⟩
      simp only [star,edges,mem_filter,mem_univ,Bool.false_eq_true,ite_false,true_and,
        mem_image,s,mem_erase,and_true]
      constructor
      · rintro ⟨hlt,ha|ha⟩
        · subst u; exact ⟨v,hlt.ne',by simp [key,hlt.le]⟩
        · subst v; exact ⟨u,hlt.ne,by simp [key,hlt.le]⟩
      · rintro ⟨w,hw,e⟩
        simp [key,min_def,max_def] at e
        grind
    rw [eq,card_image_of_injOn,cs]
    · simp [b]
    · intro u _ v _ he
      simp [key,min_def,max_def] at he
      grind
  · have eq : star true a = (s.image fun w => (a,w)) ∪ (s.image fun w => (w,a)) := by
      ext ⟨u,v⟩
      simp [star,edges,s]
      grind
    have dis : Disjoint (s.image fun w => (a,w)) (s.image fun w => (w,a)) := by
      simp [disjoint_left,s]
      grind
    rw [eq,card_union_of_disjoint dis,card_image_of_injOn,card_image_of_injOn,cs]
    · simp [b,two_mul]
    all_goals intro u _ v _ he; simp_all

lemma star_overlap (d : Bool) {a c : Fin n} (ne : a ≠ c) :
    (star d a ∩ star d c).card ≤ 2 := by
  have sub : (star d a ∩ star d c) ⊆ ({(a,c),(c,a)} : Finset (Edge n)) := by
    rintro ⟨u,v⟩
    simp [star]
    grind
  have e : (a,c) ≠ (c,a) := fun h => ne (congrArg Prod.fst h)
  simpa [e] using card_le_card sub

def Alone (d : Bool) (a : Fin n) (u : Finset (Edge n)) := Disjoint u (star d a)

lemma alone_iso {d : Bool} {a : Fin n} {u : Finset (Edge n)} (h : Alone d a u) :
    Isolate (net d u) a := by
  intro v
  constructor
  · intro e
    apply disjoint_left.mp h e.2
    refine mem_filter.mpr ⟨key_mem d e.1,?_⟩
    cases d <;> simp [key,min_def,max_def]; grind
  · intro e
    apply disjoint_left.mp h e.2
    refine mem_filter.mpr ⟨key_mem d e.1,?_⟩
    cases d <;> simp [key,min_def,max_def]; grind

def isoProb (d : Bool) (n : ℕ) (p : ℝ) := (1-p)^(b d * (n-1))
def meanIso (d : Bool) (n : ℕ) (p : ℝ) := (n:ℝ)*isoProb d n p

lemma prob_alone (d : Bool) (p : ℝ) (a : Fin n) :
    prob (edges d n) p (Alone d a) = isoProb d n p := by
  unfold Alone isoProb
  rw [prob_avoid _ _ (star_sub d a),star_card]

lemma prob_both (d : Bool) (hp : p ∈ Set.Ioo (0:ℝ) 1) (a c : Fin n) :
    prob (edges d n) p (fun u => Alone d a u ∧ Alone d c u) ≤
    (if a = c then isoProb d n p else 0) + (isoProb d n p)^2/(1-p)^2 := by
  have hq := sub_pos.mpr hp.2
  by_cases ne : a = c
  · subst c
    simp only [and_self,prob_alone,ite_true]
    exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right ne,zero_add,le_div_iff₀ (by positivity)]
  have sub := union_subset (star_sub d a) (star_sub d c)
  simp only [Alone,← disjoint_union_right,prob_avoid _ _ sub,isoProb,← pow_add,
    sq ((1-p)^_),← pow_add]
  apply pow_le_pow_of_le_one hq.le (sub_le_self _ hp.1.le)
  have h := card_union_add_card_inter (star d a) (star d c)
  rw [star_card,star_card] at h
  have := star_overlap d ne
  omega
end RT
