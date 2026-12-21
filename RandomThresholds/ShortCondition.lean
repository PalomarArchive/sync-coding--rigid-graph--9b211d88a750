module

public import RandomThresholds.ShortCounting

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}


variable {a : Frame n} {sq : Bool} {u : Finset (Edge n)} {i : Fin n}

def bad (sq : Bool) (d : ℕ) : Prop := if sq then d ≤ 1 else d = 1
lemma bad_le (sq : Bool) (d : ℕ) (h : bad sq d) : d ≤ 1 := by
  cases sq
  · exact (show d = 1 from h).le
  · exact h

lemma test_iff : Test sq u ↔ ∀ i, ¬ degreeFlag false (bad sq) i u := by
  cases sq
  · simp [Test,J,card_eq_zero,eq_empty_iff_forall_notMem,mem_leaves,degreeFlag,bad]
  · change (∀ i, 2 ≤ hits false u i) ↔ ∀ i, ¬ hits false u i ≤ 1
    exact forall_congr' fun i => by omega

def Frame.away (a : Frame n) (sq : Bool) (u : Finset (Edge n)) :=
  ∀ i, i ∉ a.verts → ¬reducedFlag false (bad sq) a.root i u

lemma spokes_inside (v : a.Valid sq) : a.spokes ⊆ inside a.verts := by
  intro e b
  obtain ⟨y,hy,rfl⟩ := mem_image.mp b
  exact (key_inside (show a.root ≠ y from fun g => v.2.1 (g.symm ▸ hy))).mpr
    ⟨mem_insert_self _ _,pair_sub a hy⟩

lemma test_away (v : a.Valid sq) (e : a.On sq u) : Test sq u ↔ a.away sq u := by
  have t (i : Fin n) (h : i ∉ a.verts) :
      u ∩ (star false i \ star false a.root) = u ∩ star false i := by
    have d := (on_spec v).mp e
    ext x
    rw [Finset.mem_inter,Finset.mem_sdiff,Finset.mem_inter]
    constructor
    · exact fun b => ⟨b.1,b.2.1⟩
    rintro ⟨g,b⟩
    refine ⟨g,b,fun m => ?_⟩
    have y : x ∈ a.spokes := by
      by_contra z
      exact disjoint_left.mp d.2 g (mem_sdiff.mpr ⟨m,z⟩)
    exact disjoint_left.mp (star_inside h) b (spokes_inside v y)
  rw [test_iff]
  unfold Frame.away reducedFlag degreeFlag hits
  constructor
  · intro g i h;rw [t _ h];exact g i
  intro g i
  by_cases h : i ∈ a.verts
  · exact fun z => (not_le.mpr (on_hits v e h)) (bad_le sq _ z)
  simpa only [t _ h] using g i h

lemma on_reads (v : a.Valid sq) :
    Reads (star false a.root ∪ a.rest sq) (a.On sq) := by
  intro u t e
  rw [on_spec v,on_spec v,disjoint_left,disjoint_left]
  have g : a.spokes ∪ a.rest sq ⊆ star false a.root ∪ a.rest sq :=
    union_subset_union (spokes_star v) (Subset.refl _)
  constructor
  · rintro ⟨b,d⟩
    exact ⟨fun _ h => (e _ (g h)).mp (b h),
      fun _ h i => d ((e _ (mem_union_left _ (mem_sdiff.mp i).1)).mpr h) i⟩
  rintro ⟨b,d⟩
  exact ⟨fun _ h => (e _ (g h)).mpr (b h),
    fun _ h i => d ((e _ (mem_union_left _ (mem_sdiff.mp i).1)).mp h) i⟩

lemma on_joint (v : a.Valid sq) (p : ℝ) :
    prob (edges false n) p (fun u => a.On sq u ∧ Test sq u) =
    prob (edges false n) p (a.On sq) * prob (edges false n) p (a.away sq) := by
  let M := star false a.root ∪ a.rest sq
  have s : M ⊆ edges false n := union_subset (star_sub _ _) ((rest_inside v).trans (inside_sub _))
  have d : Reads (edges false n \ M) (a.away sq) := by
    intro u t e
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro h
    apply not_congr
    apply reads_card _ (bad sq) u t
    intro x hx
    obtain ⟨r,l⟩ := mem_sdiff.mp hx
    refine e x (mem_sdiff.mpr ⟨star_sub _ _ r,fun g => ?_⟩)
    have sub := (rest_inside v).trans (inside_mono (erase_subset _ _))
    exact disjoint_left.mp (star_inside h) r (sub ((mem_union.mp g).resolve_left l))
  apply Eq.trans _ (prob_indep p s sdiff_subset (disjoint_left.mpr fun _ g l => (mem_sdiff.mp l).2 g) (on_reads v) d)
  exact prob_congr _ _ fun _ _ => and_congr_right fun e => test_away v e

lemma cost_iff {E : Type*} (s : Finset E) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (A B : Finset E → Prop) :
    |prob s p A - prob s p B| ≤ prob s p (fun u => ¬(A u ↔ B u)) := by
  rw [abs_sub_le_iff]
  exact ⟨(prob_cost s hp A B).trans (prob_mono _ _ hp fun _ _ h g => h.2 (g.mp h.1)),
    (prob_cost s hp B A).trans (prob_mono _ _ hp fun _ _ h g => h.2 (g.mpr h.1))⟩

theorem Window.away (h : Window n C w p) (v : a.Valid sq) :
    |prob (edges false n) p (a.away sq) - prob (edges false n) p (Test sq)| ≤
      18*cap C*(L n/n) := by
  have hn := h.big.size
  have hp := h.unit
  have z := cap_pos C
  let A := fun (i : Fin n) u => hits false u i ≤ 1
  let B := fun (i : Fin n) u => ¬(degreeFlag false (bad sq) i u ↔ reducedFlag false (bad sq) a.root i u)
  have s := cover_bound (edges false n) hp a.verts (fun u => ∃ i ∈ a.verts, A i u) A
    (lowMass (n-1) p) (fun _ _ e => e) (by
      intro i _
      have g := prob_low p (star_sub false i)
      rw [star_card,show b false = 1 from rfl,one_mul] at g
      exact g.le)
  have d := cover_bound (edges false n) hp (univ \ a.verts)
    (fun u => ∃ i ∈ univ \ a.verts, B i u) B (p*lowMass (n-2) p)
    (fun _ _ e => e) (by
      intro i hi
      have ne : a.root ≠ i := fun g => (mem_sdiff.mp hi).2 (g ▸ mem_insert_self _ _)
      simpa [extMass,cutoffMass,b] using star_change false hp ne le_rfl (bad_le sq))
  apply (cost_iff _ hp _ _).trans
  apply le_trans _ (((prob_or_le _ hp _ _).trans (add_le_add s d)).trans ?_)
  · apply prob_mono _ _ hp
    intro u _ g
    by_contra! no
    apply g
    rw [test_iff]
    constructor
    · intro e i m
      by_cases t : i ∈ a.verts
      · exact no.1 i t (bad_le sq _ m)
      exact e i t ((not_not.mp (no.2 i (mem_sdiff.mpr ⟨mem_univ _,t⟩))).mp m)
    intro e i t l
    exact e i ((not_not.mp (no.2 i (mem_sdiff.mpr ⟨mem_univ _,t⟩))).mpr l)
  have t : (a.verts.card:ℝ) ≤ 4 := by rw [valid_size v];cases sq <;> norm_num [length]
  have i : ((univ \ a.verts).card:ℝ) ≤ n := by exact_mod_cast
    (show (univ \ a.verts).card ≤ n by simpa using card_le_univ (univ \ a.verts))
  have := hp.1
  have := sub_nonneg.mpr hp.2
  have l : 0 ≤ lowMass (n-1) p := by unfold lowMass oneMass;positivity
  have m : 0 ≤ lowMass (n-2) p := by unfold lowMass oneMass;positivity
  apply (add_le_add (mul_le_mul_of_nonneg_right t l)
    (mul_le_mul_of_nonneg_right i (mul_nonneg hp.1 m))).trans
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [h.ext (j:=1) (by decide),mul_le_mul_of_nonneg_left (h.ext (j:=2) (by decide))
    (mul_nonneg (Nat.cast_nonneg n) hp.1),mul_le_mul_of_nonneg_right h.hi z.le,
    mul_le_mul_of_nonneg_right (show 1 ≤ L n by linarith [h.big.high]) z.le]

end RT.Short
