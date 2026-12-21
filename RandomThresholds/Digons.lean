module

public import RandomThresholds.Endpoints
public import RandomThresholds.LowerTail

@[expose] public section

noncomputable section
namespace RT
open Finset Real Filter Topology
variable {n : ℕ} {p : ℝ}

lemma prob_or_le {E : Type*} (s : Finset E) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (A B : Finset E → Prop) :
    prob s p (fun u => A u ∨ B u) ≤ prob s p A + prob s p B := by
  unfold prob avg
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro t _
  have hw := weight_nonneg s p hp t
  by_cases ha : A t <;> by_cases hb : B t <;> simp [ind,ha,hb,hw]

abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n
abbrev Quad (n : ℕ) := Fin n × Fin n × Fin n × Fin n
def conflict (n : ℕ) (k : ℕ) {I : Type} (f : I → Finset (Edge n)) (u : Finset (Edge n)) :=
  ∃ i, f i ⊆ edges true n ∧ (f i).card = k ∧ Disjoint u (f i)

lemma conflict_le {I : Type} [Fintype I] (hp : p ∈ Set.Icc (0:ℝ) 1)
    (k : ℕ) (f : I → Finset (Edge n)) :
    prob (edges true n) p (conflict n k f) ≤ (Fintype.card I:ℝ)*(1-p)^k := by
  let S := univ.filter fun i => f i ⊆ edges true n ∧ (f i).card = k
  apply le_trans (b := (S.card:ℝ)*(1-p)^k)
  · apply cover_bound _ hp S _ (fun i u => Disjoint u (f i))
    · rintro u _ ⟨i,h,g,e⟩
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,h,g⟩,e⟩
    · intro i hi
      obtain ⟨_,h,g⟩ := mem_filter.mp hi
      rw [prob_avoid _ _ h,g]
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
      (pow_nonneg (sub_nonneg.mpr hp.2) _)

def shared : Triple n → Finset (Edge n)
  | (a,c,v) => {(a,c),(c,a),(c,v),(v,c)}
def outgoing : Triple n → Finset (Edge n)
  | (a,c,v) => {(a,c),(c,a),(a,v),(c,v)}
def incoming : Triple n → Finset (Edge n)
  | (a,c,v) => {(a,c),(c,a),(v,a),(v,c)}
def crossArc : Quad n → Finset (Edge n)
  | (a,c,v,w) => {(a,c),(c,a),(v,w),(w,v),(c,v)}
def faults (u : Finset (Edge n)) :=
  (conflict n 4 shared u ∨ conflict n 4 outgoing u) ∨
  (conflict n 4 incoming u ∨ conflict n 5 crossArc u)

lemma absent {u : Finset (Edge n)} {a c : Fin n}
    (h : ¬net true u a c) (ne : a ≠ c) : (a,c) ∉ u := fun k => h ⟨ne,k⟩

lemma safe_common {u : Finset (Edge n)} (h : ¬faults u) : NoCommonMiss (net true u) := by
  rintro a c v ⟨ac,e,f⟩ va vc
  have i := absent e ac
  have j := absent f ac.symm
  constructor
  · by_contra! ha
    have l := absent ha.1 va.symm
    have m := absent ha.2 vc.symm
    apply h
    refine Or.inl (Or.inr ⟨(a,c,v),?_,?_,?_⟩)
    all_goals simp [outgoing,edges,disjoint_left,ac,ac.symm,va.symm,vc.symm]
    all_goals grind
  · by_contra! ha
    have l := absent ha.1 va
    have m := absent ha.2 vc
    apply h
    refine Or.inr (Or.inl ⟨(a,c,v),?_,?_,?_⟩)
    all_goals simp [incoming,edges,disjoint_left,ac,ac.symm,va.symm,vc.symm]
    all_goals grind

lemma safe_arc {u : Finset (Edge n)} (h : ¬faults u)
    {a c v w : Fin n} (h₁ : Hole (net true u) a c) (h₂ : Hole (net true u) v w)
    (av : a ≠ v) (aw : a ≠ w) (cv : c ≠ v) (cw : c ≠ w) : net true u c v := by
  obtain ⟨ac,e,f⟩ := h₁
  obtain ⟨vw,g,j⟩ := h₂
  by_contra ha
  have i₁ := absent e ac
  have i₂ := absent f ac.symm
  have i₃ := absent g vw
  have i₄ := absent j vw.symm
  have i₅ := absent ha cv
  apply h
  refine Or.inr (Or.inr ⟨(a,c,v,w),?_,?_,?_⟩)
  all_goals simp [crossArc,edges,disjoint_left,ac,ac.symm,vw,vw.symm,av,aw,cv,cw,
    cv.symm,cw.symm]
  all_goals grind

lemma safe_sep {u : Finset (Edge n)} (h : ¬faults u) : Separated (net true u) := by
  intro a c v w h₁ h₂ av aw cv
  have cw : c ≠ w := by
    intro he
    subst w
    obtain ⟨ac,e,f⟩ := h₁
    obtain ⟨vc,g,j⟩ := h₂
    have i₁ := absent e ac
    have i₂ := absent f ac.symm
    have i₃ := absent g vc
    have i₄ := absent j vc.symm
    apply h
    refine Or.inl (Or.inl ⟨(a,c,v),?_,?_,?_⟩)
    all_goals simp [shared,edges,disjoint_left,ac,ac.symm,vc,cv,av]
    all_goals grind
  have flip {x y : Fin n} (e : Hole (net true u) x y) : Hole (net true u) y x :=
    ⟨e.1.symm,e.2.2,e.2.1⟩
  exact ⟨cw,safe_arc h h₁ h₂ av aw cv cw,
    safe_arc h (flip h₂) (flip h₁) cw.symm aw.symm cv.symm av.symm⟩

def NoBad (R : Network (Fin n)) := ¬ ∃ a c, BadDigon R a c

theorem digon_error (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    law true n p (fun R => ¬ (Core R ↔ NoBad R)) ≤
    3*(n:ℝ)^3*(1-p)^4 + (n:ℝ)^4*(1-p)^5 := by
  have le : law true n p (fun R => ¬ (Core R ↔ NoBad R)) ≤ prob (edges true n) p faults := by
    apply prob_mono _ _ hp
    intro u _ he
    exact by_contra fun h => he (core_iff_no_digon net_loop (safe_sep h) (safe_common h))
  apply le.trans
  unfold faults
  apply (prob_or_le _ hp _ _).trans
  have tri (f : Triple n → Finset (Edge n)) := conflict_le hp 4 f
  have q := conflict_le hp 5 (crossArc (n := n))
  simp only [Triple,Quad,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at tri q
  apply le_trans (add_le_add ((prob_or_le _ hp _ _).trans (add_le_add (tri shared) (tri outgoing)))
    ((prob_or_le _ hp _ _).trans (add_le_add (tri incoming) q)))
  exact le_of_eq (by ring)

theorem digon_limit {p : ℕ → ℝ} (hp : Valid p)
    (h : ∀ᶠ n in atTop, t p n ≤ (L n)^4) :
    Tendsto (fun n => law true n (p n) (fun R => ¬ (Core R ↔ NoBad R))) atTop (𝓝 0) := by
  have s := ((logpow_small 16).const_mul 3).add (logpow_small 20)
  rw [mul_zero,zero_add] at s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds s
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  filter_upwards [h,eventually_gt_atTop 0] with n hn hn'
  apply (digon_error n (hp.closed n)).trans
  have nn : 0 ≤ t p n := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hp.closed n).2)
  have four := pow_le_pow_left₀ nn hn 4
  have five := pow_le_pow_left₀ nn hn 5
  unfold t at four five
  rw [← pow_mul] at four five
  have np : (0:ℝ) < n := by positivity
  apply le_of_mul_le_mul_right _ np
  rw [add_mul,add_mul,mul_assoc (3:ℝ) (_ / _),div_mul_cancel₀ _ np.ne',div_mul_cancel₀ _ np.ne']
  norm_num at four five
  linarith only [four,five]

theorem digon_approx {p : ℕ → ℝ} (hp : Valid p)
    (h : ∀ᶠ n in atTop, t p n ≤ (L n)^4) :
    Approx (fun n => law true n (p n) Core) (fun n => law true n (p n) NoBad) := by
  have g := digon_limit hp h
  have low := g.neg
  rw [neg_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · apply Eventually.of_forall
    intro n
    let f := fun u => Core (net true (n := n) u)
    let j := fun u => NoBad (net true (n := n) u)
    have a : prob (edges true n) (p n) j ≤
        prob (edges true n) (p n) f + prob (edges true n) (p n) (fun u => ¬ (f u ↔ j u)) := by
      apply le_trans _ (prob_or_le _ (hp.closed n) _ _)
      exact prob_mono _ _ (hp.closed n) (by intro u _ hu; tauto)
    exact neg_le_sub_iff_le_add.mpr a
  · apply Eventually.of_forall
    intro n
    apply sub_nonpos.mpr
    apply prob_mono _ _ (hp.closed n)
    rintro u _ hu ⟨a,c,he⟩
    exact digon_fold net_loop he hu
end RT
