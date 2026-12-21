module

public import RandomThresholds.CliqueTail

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n B : ℕ} {f : Fin n → Fin n} {u : Finset (Edge n)}

def FiberLimit (f : Fin n → Fin n) (B : ℕ) := ∀ y, (fiber f y).card ≤ B

lemma fiber_limit {R : Network (Fin n)} (loop : Loopless R) (hf : Pres R f)
    (h : CliqueLimit (Comp R) B) : FiberLimit f B := by
  intro y
  apply h
  intro i hi j hj ne
  refine ⟨ne,fun e => ?_⟩
  have g := hf e
  rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2] at g
  exact loop _ g

lemma image_bound (h : FiberLimit f B) (U : Finset (Fin n)) :
    U.card ≤ (U.image f).card * B := by
  have sub : U ⊆ (U.image f).biUnion (fiber f) := by
    intro x hx
    exact mem_biUnion.mpr ⟨f x,mem_image_of_mem _ hx,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum (fun i _ => h i)).trans (by simp)))

lemma targets_fixed (hi : Idempotent f) : targets f ⊆ fixed f := by
  intro y hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp hy
  exact mem_fixed.mpr (hi x)

lemma fixed_lower (h : FiberLimit f B) (hi : Idempotent f) : n ≤ (fixed f).card * B := by
  have eq : univ.image f = fixed f := by
    ext x
    rw [mem_fixed,mem_image]
    exact ⟨by rintro ⟨z,_,rfl⟩; exact hi z,fun e => ⟨x,mem_univ _,e⟩⟩
  simpa only [eq,card_univ,Fintype.card_fin] using image_bound h univ

lemma inside_mono {S T : Finset (Fin n)} (h : S ⊆ T) : inside S ⊆ inside T := by
  intro i hi
  obtain ⟨a,b,c⟩ := mem_inside.mp hi
  exact mem_inside.mpr ⟨a,h b,h c⟩

def targetTests (f : Fin n → Fin n) :=
  inside (fixed f) \ inside (fixed f \ targets f)

lemma targetTests_size (hi : Idempotent f) :
    ((targetTests f).card:ℝ) = (targets f).card * ((fixed f).card - ((targets f).card+1:ℝ)/2) := by
  have a := targets_fixed hi
  have c : inside (fixed f \ targets f) ⊆ inside (fixed f) := inside_mono sdiff_subset
  rw [targetTests,card_sdiff_of_subset c,Nat.cast_sub (card_le_card c),
    inside_size,inside_size,card_sdiff_of_subset a,Nat.cast_sub (card_le_card a)]
  ring

lemma targetTests_lower (hi : Idempotent f) (hf : FiberLimit f B)
    (hn : 100*(B:ℝ) ≤ n) (hb : 1 ≤ (B:ℝ)) :
    (moved f).card*(n:ℝ) ≤ 4*(B:ℝ)^2*(targetTests f).card := by
  have a : (n:ℝ) ≤ (fixed f).card * (B:ℝ) := by exact_mod_cast fixed_lower hf hi
  have b : ((moved f).card:ℝ) ≤ (targets f).card*(B:ℝ) := by
    exact_mod_cast image_bound hf (moved f)
  have c : ((targets f).card:ℝ) ≤ (fixed f).card := by exact_mod_cast card_le_card (targets_fixed hi)
  have e : (2:ℝ) ≤ (fixed f).card := by
    apply le_of_mul_le_mul_right _ (show 0 < (B:ℝ) by linarith)
    linarith only [a,hn,hb]
  have t : (↑(targets f).card:ℝ) * (fixed f).card ≤ 4*(targetTests f).card := by
    rw [targetTests_size hi]
    linarith only [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) (targets f).card),
      mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) (targets f).card)]
  linarith only [mul_le_mul b a (Nat.cast_nonneg n) (by positivity),
    mul_le_mul_of_nonneg_left t (sq_nonneg (B:ℝ))]
end RT
