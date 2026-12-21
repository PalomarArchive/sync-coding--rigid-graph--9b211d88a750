module

public import RandomThresholds.LargeSupports

@[expose] public section
noncomputable section
namespace RT
open Real Filter Finset Equiv Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool} {u : Finset (Edge n)} {σ : Perm (Fin n)}

lemma iso_image {R : Network (Fin n)} (h : Auto R σ) {i : Fin n}
    (hi : Isolate R i) : Isolate R (σ i) := by
  intro v
  obtain ⟨a,rfl⟩ := σ.surjective v
  exact ⟨fun e => (hi a).1 ((h.2 i a).mp e),fun e => (hi a).2 ((h.2 a i).mp e)⟩

lemma moved_covered (h : Auto (net d u) σ) (few : FewIsolates (net d u)) :
    σ.support.card ≤ 2*(u ∩ touched d σ.support).card := by
  let T := u ∩ touched d σ.support
  have sub : σ.support ⊆ T.image Prod.fst ∪ T.image Prod.snd := by
    intro i hi
    have ndis : ¬Disjoint u (star d i) := fun g =>
      (Perm.mem_support.mp hi) (few _ _ (iso_image h (alone_iso g)) (alone_iso g))
    obtain ⟨e,he,hs⟩ := not_disjoint_iff.mp ndis
    have ht : e ∈ T := mem_inter.mpr ⟨he,mem_biUnion.mpr ⟨i,hi,hs⟩⟩
    rcases (mem_filter.mp hs).2 with rfl|rfl
    · exact mem_union_left _ (mem_image_of_mem _ ht)
    · exact mem_union_right _ (mem_image_of_mem _ ht)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))

lemma small_touch_size (d : Bool) (U : Finset (Fin n)) (hn : 100 ≤ n)
    (hk : 5*U.card ≤ n) : 89/100*(b d:ℝ)*n*U.card ≤ (touched d U).card := by
  have le : 5*(U.card:ℝ) ≤ n := by exact_mod_cast hk
  have ng : (100:ℝ) ≤ n := by exact_mod_cast hn
  have h : 89/100*(n:ℝ) ≤ n-((U.card:ℝ)+1)/2 := by linarith
  rw [touched_size]
  linarith only [mul_le_mul_of_nonneg_left h
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (b d)) (Nat.cast_nonneg U.card))]

/-- Weighted comparison used for both ranges of support sizes. -/
lemma tilt_arithmetic {k m j r L w p B N : ℝ}
    (hk : 0 ≤ k) (hm : 0 ≤ m) (hj : j ≤ k)
    (hp : 0 ≤ p) (hw : 1 ≤ w) (hs : p*w^2 ≤ 1/100) (hl : 100 ≤ L)
    (hd : 99/100*L ≤ B*N*p)
    (hedge : (89/100*B*N*k ≤ m ∧ k ≤ 2*r) ∨ 4*k ≤ r) :
    m * (-p+p^2*w^2) + j*(p*w) - r*(L/3) ≤ -(L+L/100)*k := by
  have h1 : p*w ≤ 1/100 := le_trans
    (mul_le_mul_of_nonneg_left (by nlinarith : w ≤ w^2) hp) hs
  have h2 : -p+p^2*w^2 ≤ -(99/100)*p := by
    linarith only [mul_le_mul_of_nonneg_left hs hp]
  have e := mul_le_mul_of_nonneg_left h2 hm
  have e' := (mul_le_mul_of_nonneg_right hj (mul_nonneg hp (by linarith : 0 ≤ w))).trans
    (mul_le_mul_of_nonneg_left h1 hk)
  have gl := mul_le_mul_of_nonneg_right hl hk
  rcases hedge with ⟨a,b⟩|c
  · linarith only [e,e',gl,mul_le_mul_of_nonneg_right a hp,
      mul_le_mul_of_nonneg_right hd hk,mul_le_mul_of_nonneg_right b (by linarith : 0 ≤ L),hk]
  · linarith only [e,e',gl,mul_nonneg hm hp,
      mul_le_mul_of_nonneg_right c (by linarith : 0 ≤ L),hk]

def weightScale (n : ℕ) := exp (L n/3)
def safeAuto (d : Bool) (σ : Perm (Fin n)) (u : Finset (Edge n)) :=
  Auto (net d u) σ ∧ FewIsolates (net d u) ∧ ¬BigFail d u

theorem sparse_perm_bound (d : Bool) (σ : Perm (Fin n)) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hn : 100 ≤ n) (hl : 100 ≤ L n) (hd : 99/100*L n ≤ (b d:ℝ)*n*p)
    (hs : p*(weightScale n)^2 ≤ 1/100) :
    prob (edges d n) p (safeAuto d σ) ≤ exp (-(L n + L n/100)*σ.support.card) := by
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
  have g : prob (edges d n) p (safeAuto d σ) ≤ exp (v-(v-D)) := by
    apply exp_markov _ hp _ X nn _ ma
    intro t _ ht
    have st : Stable f t := auto_stable ht.1
    have hc : (89/100*(b d:ℝ)*n*σ.support.card ≤ (M.card:ℝ) ∧
        (σ.support.card:ℝ) ≤ 2*((t ∩ M).card:ℝ)) ∨ 4*(σ.support.card:ℝ) ≤ (t ∩ M).card := by
      rcases le_or_gt (5*σ.support.card) n with h|h
      · exact Or.inl ⟨small_touch_size d _ hn h,by exact_mod_cast moved_covered ht.1 ht.2.1⟩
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

theorem sparse_residual_bound (d : Bool) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hn : 100 ≤ n) (hl : 200 ≤ L n) (hd : 99/100*L n ≤ (b d:ℝ)*n*p)
    (hs : p*(weightScale n)^2 ≤ 1/100) :
    law d n p ResidualSym ≤ exp (-(n:ℝ)) + exp (-(L n/100))/(1-exp (-(L n/100))) := by
  let F := fun t => ∃ σ : Perm (Fin n), σ ≠ 1 ∧ safeAuto d σ t
  have e : law d n p ResidualSym ≤ prob (edges d n) p (fun t => BigFail d t ∨ F t) := by
    apply prob_mono _ _ hp
    intro t _ ht
    by_cases bad : BigFail d t
    · exact Or.inl bad
    obtain ⟨σ,ne,a⟩ := witness_aut ht.2
    exact Or.inr ⟨σ,ne,a,ht.1,bad⟩
  apply e.trans
  apply (prob_or_le _ hp _ _).trans
  apply add_le_add (big_fail_bound d hp hn (by linarith))
  exact permutation_bound d (by omega) hp F (safeAuto d) (fun _ _ h => h)
    (by linarith : 0 < L n/100) (fun σ _ => sparse_perm_bound d σ hp hn (by linarith) hd hs)
end RT
