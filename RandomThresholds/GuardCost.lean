module

public import RandomThresholds.QuantitativeDigons

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n k : ℕ} {p : ℝ} {x y : Fin n} {V : Finset (Fin n)} {M : Finset (Edge n)}

def exits (y : Fin n) (V : Finset (Fin n)) :=
  (univ \ V).image (fun z => (y,z))

lemma exits_bound (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hv : V.card ≤ 4) (hy : y ∈ V) (hm : M ⊆ edges true n) :
    prob (edges true n) p (fun u => exits y V ⊆ u ∧ Disjoint u M) ≤
      exp (-(n*(1-p)/2)) * (1-p)^M.card := by
  have hq := sub_nonneg.mpr hp.2
  have sub : exits y V ⊆ edges true n := by
    intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    have ne : y ≠ z := fun eq => (mem_sdiff.mp hz).2 (eq ▸ hy)
    simp [edges,ne]
  by_cases d : Disjoint (exits y V) M
  · rw [prob_cylinder p sub hm d]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq _)
    have g := pow_absent (show 1-p ∈ Set.Icc (0:ℝ) 1 from
      ⟨hq,sub_le_self _ hp.1⟩) (exits y V).card
    rw [sub_sub_cancel] at g
    apply g.trans
    rw [exp_le_exp]
    have c : (exits y V).card = n-V.card := by
      rw [exits,card_image_of_injective _ (by intro a b h; exact (Prod.mk.inj h).2),
        card_sdiff_of_subset (subset_univ V),card_univ,Fintype.card_fin]
    have e : (n:ℝ) ≤ 2*(exits y V).card := by exact_mod_cast (show n ≤ 2*(exits y V).card by omega)
    linarith only [mul_le_mul_of_nonneg_right e hq]
  · have g (u : Finset (Edge n)) : ¬ (exits y V ⊆ u ∧ Disjoint u M) :=
      fun a => d (Disjoint.mono_left a.1 a.2)
    simp only [prob,ind,ite_eq_right (g _),avg_const]
    positivity

/-- Further specified omissions disjoint from the original witness. -/
def extraMiss (M : Finset (Edge n)) (k : ℕ) (B u : Finset (Edge n)) :=
  B ⊆ edges true n ∧ B.card = k ∧ Disjoint B M ∧ Disjoint u (B ∪ M)

lemma extra_cost (hp : p ∈ Set.Icc (0:ℝ) 1) (hm : M ⊆ edges true n)
    {I : Type*} [Fintype I] (B : I → Finset (Edge n)) (k : ℕ) :
    prob (edges true n) p (fun u => ∃ i, extraMiss M k (B i) u) ≤
      (Fintype.card I:ℝ)*(1-p)^(k+M.card) := by
  let S := univ.filter fun i => B i ⊆ edges true n ∧ (B i).card = k ∧ Disjoint (B i) M
  have hq := sub_nonneg.mpr hp.2
  apply le_trans (b := (S.card:ℝ)*(1-p)^(k+M.card))
  · apply cover_bound _ hp S _ (fun i u => Disjoint u (B i ∪ M))
    · rintro u _ ⟨i,g,h,d,e⟩
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,g,h,d⟩,e⟩
    · intro i hi
      obtain ⟨_,g,h,d⟩ := mem_filter.mp hi
      rw [prob_avoid _ _ (union_subset g hm),card_union_of_disjoint d,h]
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)

def Guard (R : Network (Fin n)) (x y : Fin n) :=
  ∀ z, z ≠ x → z ≠ y → R x z → ¬R y z → ∃ w, Hole R z w

def guardFactor (n : ℕ) (q : ℝ) := exp (-(n*q/2)) + 2*n*q^2 + (n:ℝ)^2*q^3
end RT
