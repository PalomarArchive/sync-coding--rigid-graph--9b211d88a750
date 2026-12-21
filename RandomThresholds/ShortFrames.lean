module

public import RandomThresholds.ShortResidual

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}


def options (V : Finset (Fin n)) (sq : Bool) (x : Fin n) (M : Finset (Fin n)) :=
  if sq then V \ insert x M else {x}
def rooted (V : Finset (Fin n)) (sq : Bool) (x : Fin n) :=
  (powersetCard 2 (V.erase x)).biUnion fun M =>
    (options V sq x M).image (Frame.mk x M)
def frames (V : Finset (Fin n)) (sq : Bool) := V.biUnion (rooted V sq)

def nu (sq : Bool) (n : ℕ) (p : ℝ) :=
  (n.descFactorial (length sq) : ℝ)/2*p^(length sq)*(1-p)^(n-3)

variable {sq : Bool} {a : Frame n} {V : Finset (Fin n)} {x : Fin n}

lemma frame_mem : a ∈ frames V sq ↔ a.Valid sq ∧ a.verts ⊆ V := by
  rcases a with ⟨x,M,z⟩
  cases sq <;>
    simp [frames,rooted,options,Frame.Valid,Frame.verts,insert_subset_iff,subset_erase]
  all_goals grind

lemma frame_univ : a ∈ frames univ sq ↔ a.Valid sq := by simp [frame_mem]

lemma rooted_size (h : x ∈ V) (sq : Bool) :
    (rooted V sq x).card = (V.card-1).choose 2 * (if sq then V.card-3 else 1) := by
  unfold rooted
  rw [card_biUnion]
  · have e (M) (hM : M ∈ powersetCard 2 (V.erase x)) :
        ((options V sq x M).image (Frame.mk x M)).card =
          (if sq then V.card-3 else 1) := by
      rw [card_image_of_injective _ (by intro i j g;simpa using g)]
      obtain ⟨m,c⟩ := mem_powersetCard.mp hM
      have s : insert x M ⊆ V := insert_subset_iff.mpr ⟨h,m.trans (erase_subset _ _)⟩
      have d : x ∉ M := fun i => notMem_erase _ _ (m i)
      cases sq <;> simp [options,card_sdiff_of_subset s,card_insert_of_notMem d,c]
    rw [sum_congr rfl e,sum_const,card_powersetCard,card_erase_of_mem h,smul_eq_mul]
  intro M _ N _ ne
  apply disjoint_left.mpr
  intro a i j
  obtain ⟨z,_,rfl⟩ := mem_image.mp i
  obtain ⟨w,_,e⟩ := mem_image.mp j
  exact ne (congrArg Frame.pair e.symm)

lemma frame_size (V : Finset (Fin n)) (sq : Bool) :
    (frames V sq).card = V.card * ((V.card-1).choose 2 * (if sq then V.card-3 else 1)) := by
  unfold frames
  rw [card_biUnion]
  · rw [sum_congr rfl (fun _ h => rooted_size h sq),sum_const,smul_eq_mul]
  intro x _ y _ ne
  apply disjoint_left.mpr
  intro a i j
  obtain ⟨M,_,h⟩ := mem_biUnion.mp i
  obtain ⟨N,_,g⟩ := mem_biUnion.mp j
  obtain ⟨z,_,rfl⟩ := mem_image.mp h
  obtain ⟨w,_,e⟩ := mem_image.mp g
  exact ne (congrArg Frame.root e.symm)

lemma frame_count (hn : 3 ≤ n) (sq : Bool) :
    ((frames (univ : Finset (Fin n)) sq).card:ℝ) = n.descFactorial (length sq)/2 := by
  rw [frame_size,card_univ,Fintype.card_fin]
  cases sq <;> simp [length,Nat.descFactorial_succ,Nat.cast_choose_two,
    Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_sub (show 2 ≤ n by omega),Nat.cast_sub hn] <;> ring

lemma frame_bound (h : V.card ≤ 8) (sq : Bool) : (frames V sq).card ≤ 1344 := by
  rw [frame_size]
  exact (Nat.mul_le_mul h (Nat.mul_le_mul
    (Nat.choose_le_choose 2 (show V.card-1 ≤ 7 by omega))
    (show (if sq then V.card-3 else 1) ≤ 8 by split <;> omega))).trans (by decide)

end RT.Short
