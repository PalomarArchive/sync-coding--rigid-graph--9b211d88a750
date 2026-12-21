module

public import RandomThresholds.OneMove

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {i j : Fin n} {u : Finset (Edge n)}

lemma noFold_stranded (hc : NoFold (net true u)) (h : hits true u i = 1) :
    ∃ out j, stranded out i j u := by
  obtain ⟨⟨a,c⟩,eq⟩ := card_eq_one.mp h
  have e : (a,c) ∈ u ∩ star true i := by rw [eq]; simp
  obtain ⟨hu,hk⟩ := mem_inter.mp e
  obtain ⟨he,hi⟩ := mem_filter.mp hk
  have ac : a ≠ c := edge_ne he
  obtain ⟨out,j,ij,eq'⟩ : ∃ out j, i ≠ j ∧ (a,c) = orient out i j := by
    change a = i ∨ c = i at hi
    rcases hi with rfl|rfl
    · exact ⟨true,c,ac,rfl⟩
    · exact ⟨false,a,ac.symm,rfl⟩
  rw [eq'] at hu eq
  have uni (e) (h1 : e ∈ u) (h2 : e ∈ star true i) : e = orient out i j :=
    mem_singleton.mp (eq ▸ (show e ∈ u ∩ star true i from mem_inter.mpr ⟨h1,h2⟩))
  refine ⟨out,j,ij,hu,disjoint_left.mpr ?_⟩
  intro x hx hx'
  rcases mem_union.mp hx' with ho|ha
  · obtain ⟨hs,hn⟩ := mem_sdiff.mp ho
    rw [uni _ hx hs,arcs_swap] at hn
    exact hn (orient_mem _ _ _)
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
  obtain ⟨kj,ki,_⟩ := by simpa only [mem_erase] using hk
  have l (z) (hz : net true u i z) : (i,z) = orient out i j :=
    uni (i,z) hz.2 (by simp [star,edges,hz.1])
  have r (z) (hz : net true u z i) : (z,i) = orient out i j :=
    uni (z,i) hz.2 (by simp [star,edges,hz.1])
  apply hc (Ne.symm ki)
  cases out
  · constructor
    · intro z hz
      have g := l z hz
      simp [orient,ij] at g
    · intro z hz
      have g : z = j := congrArg Prod.fst (r z hz)
      subst z
      exact ⟨Ne.symm kj,hx⟩
  · constructor
    · intro z hz
      have g : z = j := congrArg Prod.snd (l z hz)
      subst z
      exact ⟨kj,hx⟩
    · intro z hz
      have g := r z hz
      simp [orient,ij] at g

def rareNoFold {n : ℕ} (u : Finset (Edge n)) := NoFold (net true u) ∧ ¬twoPlus true u

theorem rare_noFold_bound (hn : 2 ≤ n) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    prob (edges true n) p rareNoFold ≤ 2*(n:ℝ)^2*p*(1-p)^(3*(n-2)) := by
  have e := cover_bound (edges true n) hp (univ : Finset (Bool × Fin n × Fin n))
    rareNoFold (fun a => stranded a.1 a.2.1 a.2.2) (p*(1-p)^(3*(n-2))) (by
      rintro u _ ⟨hc,h⟩
      unfold twoPlus at h
      push Not at h
      obtain ⟨i,hi⟩ := h
      have h0 := noFold_hits hn hc i
      obtain ⟨out,j,e⟩ := noFold_stranded hc (show hits true u i = 1 by omega)
      exact ⟨(out,i,j),mem_univ _,e⟩) (fun _ _ => stranded_bound hp _ _ _)
  simp only [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_ofNat] at e
  apply e.trans
  exact le_of_eq (by ring)

variable {p : ℕ → ℝ}

lemma rare_noFold_large (hp : Valid p) {a : ℝ}
    (ha : ∀ᶠ n in atTop, a ≤ shift true p n) :
    Tendsto (fun n => prob (edges true n) (p n) rareNoFold) atTop (𝓝 0) := by
  have h : ∀ᶠ n : ℕ in atTop, L n ≤ 5 * (n:ℝ)*p n / 2 := by
    filter_upwards [ha,log_top.eventually (eventually_ge_atTop (-5*a))] with n e l
    norm_num [shift,b] at e
    linarith only [e,show -5*a ≤ L n from l]
  have up : Tendsto (fun n : ℕ => n*p n/2) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (log_top.atTop_div_const (by norm_num : (0:ℝ)<5))
    filter_upwards [h] with n hn
    linarith only [hn]
  have lim := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp up).const_mul (4*exp 6)
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun n => (prob_bounds _ _ (hp.closed n) _).1) ?_
  filter_upwards [h,eventually_ge_atTop 2] with n he hn
  apply (rare_noFold_bound hn (hp.closed n)).trans
  have g : (n:ℝ)*(1-p n)^(3*(n-2)) ≤ exp 6 * exp (-(n*p n/2)) := by
    have pos : (0:ℝ)<n := by positivity
    rw [← exp_log pos,← exp_log (pow_pos (sub_pos.mpr (hp n).2) (3*(n-2))),
      ← exp_add,← exp_add,exp_le_exp,log_pow,exp_log pos]
    have e := mul_le_mul_of_nonneg_left (log_absent (hp n)).2
      (Nat.cast_nonneg (α := ℝ) (3*(n-2)))
    simp only [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_ofNat] at e ⊢
    unfold L at he
    linarith only [he,e,(hp n).2]
  simp only [Function.comp_apply,pow_one]
  linarith only [mul_le_mul_of_nonneg_left g (mul_nonneg (Nat.cast_nonneg n) (hp n).1.le)]

theorem rare_noFold_vanish (hp : Valid p) :
    Tendsto (fun n => prob (edges true n) (p n) rareNoFold) atTop (𝓝 0) := by
  apply reassemble (fun n r => (b true:ℝ)*n*r-L n)
    (fun n r => prob (edges true n) r rareNoFold) (shift_realize true) _ _ _ hp
  · intro q hq e
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (isolates_diverge true hq e 0)
      (Eventually.of_forall fun n => (prob_bounds _ _ (hq.closed n) _).1) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    apply prob_mono _ _ (hq.closed n)
    intro u _ h
    change NumIsolates (net true u) ≤ 0
    rw [Nat.le_zero,NumIsolates,card_eq_zero,eq_empty_iff_forall_notMem]
    exact fun i hi => noFold_iso hn h.1 i (mem_filter.mp hi).2
  · intro q hq e
    exact rare_noFold_large hq (a := 0) (e.eventually (eventually_ge_atTop 0))
  · intro q hq c e
    exact rare_noFold_large hq (a := c-1)
      (e.eventually (le_mem_nhds (show c-1 < c by linarith)))

end RT
