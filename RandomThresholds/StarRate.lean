module

public import RandomThresholds.StarDependence

@[expose] public section
noncomputable section
namespace RT
open Real Finset
open scoped Classical

variable {n : ℕ} {p δ : ℝ} {d : Bool} {k : ℕ} {P : ℕ → Prop}

lemma flag_bounds (hn : 2 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hk : k ≤ 1) (hP : ∀ a, P a → a ≤ k)
    (he : ∀ i : Fin n, prob (edges d n) p (degreeFlag d P i) = δ) :
    δ ∈ Set.Icc (0:ℝ) 1 ∧ δ ≤ extMass d k n p := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : j ≠ i := by simp [i,j]
  rw [← he i,← external_mass d ne p hk]
  refine ⟨prob_bounds _ _ hp _,prob_mono _ _ hp ?_⟩
  intro u _ hu
  have h : (u ∩ star d i).card ≤ k := hP _ hu
  rw [hit_split u (star d i) (star d j)] at h
  exact le_trans (Nat.le_add_left _ _) h

def starCost (d : Bool) (k n : ℕ) (p : ℝ) :=
  (4*b d*p + 2/n)*(n*extMass d k n p)^2

lemma star_error_bound (hn : 2 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hδ : 0 ≤ δ) (e : δ ≤ extMass d k n p) :
    starError d k n p δ ≤ starCost d k n p := by
  have h := hp.1
  have g := hδ.trans e
  apply le_trans (b := starError d k n p (extMass d k n p))
  · unfold starError
    gcongr
  · exact le_of_eq (by unfold starCost starError; field_simp; ring)

theorem degree_count_tv (hn : 2 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hk : k ≤ 1) (hP : ∀ a, P a → a ≤ k)
    (he : ∀ i : Fin n, prob (edges d n) p (degreeFlag d P i) = δ) (Q : ℕ → Prop) :
    |indicatorLaw (edges d n) p (degreeFlag d P) univ Q - poissonEvent (n*δ) Q| ≤
      starCost d k n p := by
  obtain ⟨a,b⟩ := flag_bounds hn hp hk hP he
  exact (star_tv d hp hk hP a he Q).trans (star_error_bound hn hp a.1 b)

lemma isolate_flag_count (d : Bool) (u : Finset (Edge n)) :
    indicatorCount (degreeFlag d (· = 0)) univ u = NumIsolates (net d u) := by
  rw [iso_num_net,indicatorCount,isoNumber]
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,degreeFlag,hits_zero]

theorem isolate_tv (d : Bool) (hn : 2 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) (Q : ℕ → Prop) :
    |law d n p (fun R => Q (NumIsolates R)) - poissonEvent (meanIso d n p) Q| ≤
      starCost d 0 n p := by
  have h (i : Fin n) : prob (edges d n) p (degreeFlag d (· = 0) i) = isoProb d n p := by
    unfold degreeFlag hits
    simp only [prob_count p (star_sub d i) 0,star_card,isoProb]
    simp
  have a := degree_count_tv hn hp (by decide : 0 ≤ 1) (fun _ he => he.le) h Q
  simpa only [law,meanIso,indicatorLaw,isolate_flag_count] using a

theorem leaf_tv (d : Bool) (hn : 2 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) (Q : ℕ → Prop) :
    |prob (edges d n) p (fun u => Q (J d u)) - poissonEvent (leafMean d n p) Q| ≤
      starCost d 1 n p := by
  have h (i : Fin n) : prob (edges d n) p (degreeFlag d (· = 1) i) =
      oneMass (b d*(n-1)) p := by
    unfold degreeFlag hits
    simp only [prob_one p (star_sub d i),star_card]
  have eq (u : Finset (Edge n)) : indicatorCount (degreeFlag d (· = 1)) univ u = J d u := by
    rw [indicatorCount,J,leaves]
    congr 1
    ext i
    rw [mem_filter,mem_filter]
    rfl
  simpa only [indicatorLaw,eq,leafMean] using degree_count_tv hn hp (le_refl 1) (fun _ he => he.le) h Q

def lowCount (d : Bool) (u : Finset (Edge n)) :=
  indicatorCount (degreeFlag d (· ≤ 1)) univ u

def lowMean (d : Bool) (n : ℕ) (p : ℝ) := n*lowMass (b d*(n-1)) p

theorem low_count_tv (d : Bool) (hn : 2 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) (Q : ℕ → Prop) :
    |prob (edges d n) p (fun u => Q (lowCount d u)) - poissonEvent (lowMean d n p) Q| ≤
      starCost d 1 n p := by
  have h (i : Fin n) : prob (edges d n) p (degreeFlag d (· ≤ 1) i) =
      lowMass (b d*(n-1)) p := by
    unfold degreeFlag hits
    simp only [prob_low p (star_sub d i),star_card]
  exact degree_count_tv hn hp (le_refl 1) (fun _ he => he) h Q
end RT
