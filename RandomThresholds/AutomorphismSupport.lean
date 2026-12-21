module

public import RandomThresholds.SharpBound

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

open Equiv
variable {n : ℕ} {p : ℝ} {d : Bool} {u : Finset (Edge n)} {σ : Perm (Fin n)}

def MovesNonisolated (R : Network (Fin n)) := ∃ f, Auto R f ∧ ∃ x, ¬ Isolate R x ∧ f x ≠ x

lemma normalize_auto {R : Network (Fin n)} (h : MovesNonisolated R) :
    ∃ σ : Perm (Fin n), σ ≠ 1 ∧ Auto R σ ∧ ∀ i, Isolate R i → σ i = i := by
  obtain ⟨f,hf,x,hx,ne⟩ := h
  let g := fun i => if Isolate R i then i else f i
  have e (i) (a : Isolate R (f i)) : Isolate R i := by
    intro j
    exact ⟨fun h => (a (f j)).1 ((hf.2 i j).mpr h),
      fun h => (a (f j)).2 ((hf.2 j i).mpr h)⟩
  have inj : Function.Injective g := by
    intro i j a
    by_cases hi : Isolate R i <;> by_cases hj : Isolate R j <;> simp [g,hi,hj] at a
    · exact a
    · exact (hj (e j (a ▸ hi))).elim
    · exact (hi (e i (a.symm ▸ hj))).elim
    · exact hf.1.1 a
  have pr : Pres R g := by
    intro i j he
    have a : ¬Isolate R i := fun l => (l j).1 he
    have b : ¬Isolate R j := fun l => (l i).2 he
    simpa [g,a,b] using (hf.2 i j).mpr he
  have aut := inj_auto pr inj
  refine ⟨Equiv.ofBijective g aut.1,?_,aut,?_⟩
  · intro eq
    have a : g x = x := DFunLike.congr_fun eq x
    exact ne (by simpa [g,hx] using a)
  · intro i hi
    change g i = i
    simp [g,hi]

lemma covered_nonisolated (fix : ∀ i, Isolate (net d u) i → σ i = i) :
    σ.support.card ≤ 2*(u ∩ touched d σ.support).card := by
  let T := u ∩ touched d σ.support
  have sub : σ.support ⊆ T.image Prod.fst ∪ T.image Prod.snd := by
    intro i hi
    have ndis : ¬Disjoint u (star d i) := fun g =>
      (Perm.mem_support.mp hi) (fix i (alone_iso g))
    obtain ⟨e,he,hs⟩ := not_disjoint_iff.mp ndis
    have ht : e ∈ T := mem_inter.mpr ⟨he,mem_biUnion.mpr ⟨i,hi,hs⟩⟩
    rcases (mem_filter.mp hs).2 with rfl|rfl
    · exact mem_union_left _ (mem_image_of_mem _ ht)
    · exact mem_union_right _ (mem_image_of_mem _ ht)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))

def activeAuto (d : Bool) (σ : Perm (Fin n)) (u : Finset (Edge n)) :=
  Auto (net d u) σ ∧ (∀ i, Isolate (net d u) i → σ i = i) ∧ ¬BigFail d u

theorem active_perm_bound (d : Bool) (σ : Perm (Fin n)) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hn : 100 ≤ n) (hl : 100 ≤ L n) (hd : 99/100*L n ≤ (b d:ℝ)*n*p)
    (hs : p*(weightScale n)^2 ≤ 1/100) :
    prob (edges d n) p (activeAuto d σ) ≤ exp (-(L n + L n/100)*σ.support.card) := by
  let M := touched d σ.support
  let f := keyMap d σ
  let w := weightScale n
  let v := (M.card:ℝ)*(-p+p^2*w^2) + ((M.filter fun i => f i = i).card:ℝ)*(p*w)
  let D := -(L n+L n/100)*(σ.support.card:ℝ)
  have hw : 1 ≤ w := one_le_exp_iff.mpr (by linarith)
  have hq : (1-p)^2 + (p*w)^2 ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left hs hp.1,mul_le_mul_of_nonneg_left hp.2 hp.1,
      hp.1, show w = weightScale n from rfl]
  have ma := mgf_stable (keys_stable d σ) hp hw hq M (touched_sub _ _)
  let X := fun t => ind (Stable f t) * w^(t ∩ M).card
  have nn (t) : 0 ≤ X t := by
    unfold X ind
    split <;> simp [pow_nonneg (show 0 ≤ w by linarith) (t ∩ M).card]
  have g : prob (edges d n) p (activeAuto d σ) ≤ exp (v-(v-D)) := by
    apply exp_markov _ hp _ X nn _ ma
    intro t _ ht
    have st : Stable f t := auto_stable ht.1
    have hc : (89/100*(b d:ℝ)*n*σ.support.card ≤ (M.card:ℝ) ∧
        (σ.support.card:ℝ) ≤ 2*((t ∩ M).card:ℝ)) ∨ 4*(σ.support.card:ℝ) ≤ (t ∩ M).card := by
      rcases le_or_gt (5*σ.support.card) n with h|h
      · exact Or.inl ⟨small_touch_size d _ hn h,by exact_mod_cast covered_nonisolated ht.2.1⟩
      · have hh : 4*σ.support.card ≤ (t ∩ M).card :=
          le_of_not_gt fun bad => ht.2.2 ⟨σ.support,h,bad⟩
        exact Or.inr (by exact_mod_cast hh)
    have e : v - ((t ∩ M).card:ℝ)*(L n/3) ≤ D :=
      tilt_arithmetic (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_le.mpr (fixed_touch d σ))
        hp.1 hw hs hl hd hc
    simp only [X,ind,st,ite_true,one_mul,w,weightScale,← exp_nat_mul,exp_le_exp]
    linarith only [e]
  rw [sub_sub_cancel] at g
  exact g

theorem active_residual_bound (d : Bool) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hn : 100 ≤ n) (hl : 200 ≤ L n) (hd : 99/100*L n ≤ (b d:ℝ)*n*p)
    (hs : p*(weightScale n)^2 ≤ 1/100) :
    law d n p MovesNonisolated ≤ exp (-(n:ℝ)) + exp (-(L n/100))/(1-exp (-(L n/100))) := by
  let F := fun t => ∃ σ : Perm (Fin n), σ ≠ 1 ∧ activeAuto d σ t
  have e : law d n p MovesNonisolated ≤ prob (edges d n) p (fun t => BigFail d t ∨ F t) := by
    apply prob_mono _ _ hp
    intro t _ ht
    by_cases bad : BigFail d t
    · exact Or.inl bad
    obtain ⟨σ,ne,a,fix⟩ := normalize_auto ht
    exact Or.inr ⟨σ,ne,a,fix,bad⟩
  apply e.trans
  apply (prob_or_le _ hp _ _).trans
  apply add_le_add (big_fail_bound d hp hn (by linarith))
  exact permutation_bound d (by omega) hp F (activeAuto d) (fun _ _ h => h)
    (by linarith : 0 < L n/100) (fun σ _ => active_perm_bound d σ hp hn (by linarith) hd hs)

theorem nonisolated_bound (d : Bool) {p : ℕ → ℝ} (hp : Valid p)
    (hs : ∀ᶠ n in atTop, p n ≤ 3/4)
    (ha : ∃ C, ∀ᶠ n in atTop, C ≤ shift d p n) :
    Tendsto (fun n => law d n (p n) MovesNonisolated) atTop (𝓝 0) := by
  obtain ⟨C,hc⟩ := ha
  have sparse := (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).add (geom_tail scaled_log_top)
  rw [zero_add] at sparse
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => lt_of_lt_of_le ha (prob_bounds _ _ (hp.closed n) _).1
  intro a ha
  filter_upwards [hs,hc,weight_tiny,eventually_ge_atTop 100,
    log_top.eventually (eventually_ge_atTop 200),log_top.eventually (eventually_ge_atTop (-100*C)),
    sparse.eventually (gt_mem_nhds ha),(geom_tail log_top).eventually (gt_mem_nhds ha)]
    with n hn e hW ng hl hL hsp hcen
  change 200 ≤ L n at hl
  have hd : 99/100*L n ≤ (b d:ℝ)*n*p n := by
    unfold shift at e
    linarith only [e,show -100*C ≤ L n from hL]
  by_cases hu : (n:ℝ)*p n ≤ 24*L n
  · exact lt_of_le_of_lt (active_residual_bound d (hp.closed n) ng hl hd (hW _ hu)) hsp
  · have g : 6*L n ≤ (n:ℝ)*p n*(1-p n) := by
      have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hp n).1.le
      linarith only [hu,mul_le_mul_of_nonneg_left hn nn]
    have sub : law d n (p n) MovesNonisolated ≤ law d n (p n) (fun R => ¬Asym R) := by
      apply prob_mono _ _ (hp.closed n)
      rintro u _ ⟨f,hf,x,_,ne⟩ a
      exact ne (congrFun (a f hf) x)
    exact lt_of_le_of_lt (sub.trans (central_asym_bound d (hp.closed n) (by omega) g)) hcen
end RT
