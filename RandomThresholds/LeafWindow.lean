module

public import RandomThresholds.LeafScale

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {p : ℕ → ℝ} {c : ℝ} {d : Bool}

theorem leaf_moment_limit (hp : Valid p) (hs : Tendsto (leafShift d p) atTop (𝓝 c)) (k : ℕ) :
    Tendsto (fun n => leafMoment d n (p n) k) atTop (𝓝 ((exp (-c))^k / k.factorial)) := by
  have lo := scaled_choose_limit (s := fun n => oneMass (b d*(n-k)) (p n))
    (external_one_limit hp hs k) k
  have hi := scaled_choose_limit (s := fun n => lowMass (b d*(n-k)) (p n))
    (external_low_limit hp hs k) k
  have e := (((tendsto_const_nhds (x := (1:ℝ))).sub (window_scale hp hs).1).pow (k*(b d*k))).mul lo
  rw [sub_zero,one_pow,one_mul] at e
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' e hi
    (Eventually.of_forall fun n => (leaf_bounds d n k (hp.closed n)).1)
    (Eventually.of_forall fun n => (leaf_bounds d n k (hp.closed n)).2)

theorem leaf_poisson (hp : Valid p) (hs : Tendsto (leafShift d p) atTop (𝓝 c)) (r : ℕ) :
    Tendsto (fun n => prob (edges d n) (p n) (fun u => J d u = r)) atTop
      (𝓝 (poissonMass (exp (-c)) r)) :=
  poisson_of_moments (edges d) hp (fun _ => J d) (leaf_moment_limit hp hs) r

theorem no_leaf_window (hp : Valid p) (hs : Tendsto (leafShift d p) atTop (𝓝 c)) :
    Tendsto (fun n => prob (edges d n) (p n) (fun u => J d u = 0)) atTop (𝓝 (F c)) := by
  simpa [F,poissonMass] using leaf_poisson hp hs 0

lemma hits_zero {n : ℕ} {u : Finset (Edge n)} {i : Fin n} :
    hits d u i = 0 ↔ i ∈ isoSet d u := by
  simp [hits,isoSet,Alone,disjoint_iff_inter_eq_empty]

lemma twoPlus_iff {n : ℕ} {u : Finset (Edge n)} :
    twoPlus d u ↔ J d u = 0 ∧ NumIsolates (net d u) = 0 := by
  rw [iso_num_net,J,isoNumber,card_eq_zero,card_eq_zero]
  simp only [eq_empty_iff_forall_notMem,mem_leaves,← hits_zero,twoPlus]
  constructor
  · intro h
    exact ⟨fun i => by have := h i; omega,fun i => by have := h i; omega⟩
  · rintro ⟨h,g⟩ i
    have := h i
    have := g i
    omega

lemma twoPlus_of_limits {a : ℝ} (hp : Valid p)
    (hj : Tendsto (fun n => prob (edges d n) (p n) (fun u => J d u = 0)) atTop (𝓝 a))
    (hi : Tendsto (shift d p) atTop atTop) :
    Tendsto (fun n => prob (edges d n) (p n) (twoPlus d)) atTop (𝓝 a) := by
  have e := (hj.add (no_isolates_above d hp hi)).sub (tendsto_const_nhds (x := (1:ℝ)))
  rw [add_sub_cancel_right] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' e hj ?_ ?_
  · exact Eventually.of_forall fun n => (prob_and_ge _ _ (hp.closed n) (fun u => J d u = 0)
      (fun u => NumIsolates (net d u) = 0)).trans
      (prob_mono _ _ (hp.closed n) fun _ _ h => twoPlus_iff.mpr h)
  · exact Eventually.of_forall fun n => prob_mono _ _ (hp.closed n) fun _ _ h =>
      (twoPlus_iff.mp h).1

lemma shift_eq_sum (d : Bool) (p : ℕ → ℝ) :
    shift d p = fun n => log (L n) + leafShift d p n := by
  funext n
  unfold shift leafShift sizeMean K
  ring

theorem twoPlus_window (hp : Valid p) (hs : Tendsto (leafShift d p) atTop (𝓝 c)) :
    Tendsto (fun n => prob (edges d n) (p n) (twoPlus d)) atTop (𝓝 (F c)) := by
  apply twoPlus_of_limits hp (no_leaf_window hp hs)
  rw [shift_eq_sum]
  exact ll_top.atTop_add hs
end RT
