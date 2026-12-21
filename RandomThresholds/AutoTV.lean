module

public import RandomThresholds.AutoCount

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma law_fault_le (d : Bool) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (P Q E : Network (Fin n) → Prop)
    (h : ∀ R, Loopless R → ¬E R → (P R ↔ Q R)) :
    |law d n p P - law d n p Q| ≤ law d n p E := by
  rw [abs_sub_le_iff]
  constructor
  · apply (prob_cost _ hp _ _).trans
    apply prob_mono _ _ hp
    exact fun _ _ a => by_contra fun e => a.2 ((h _ net_loop e).mp a.1)
  · apply (prob_cost _ hp _ _).trans
    apply prob_mono _ _ hp
    exact fun _ _ a => by_contra fun e => a.2 ((h _ net_loop e).mpr a.1)

lemma RateOrder.moves_rate (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) (hd : 99/100*L n ≤ trialMean d n p) :
    law d n p MovesNonisolated ≤ 3*symRate n := by
  have c := Set.Ioo_subset_Icc_self hp
  rcases le_total (n*p) (24*L n) with e|e
  · have g : RateRange d n p := ⟨o.size,o.large,hp,e⟩
    exact (active_residual_bound d c o.size (by linarith only [o.large]) hd g.weight).trans
      (small_sym_error o.size o.large)
  · have a : law d n p MovesNonisolated ≤ law d n p (fun R => ¬Asym R) := by
      apply prob_mono _ _ c
      rintro u _ ⟨f,hf,x,_,ne⟩ g
      exact ne (congrFun (g f hf) x)
    have g := o.asym_late d hp h e
    unfold law at a g ⊢
    rw [prob_not] at a
    linarith only [a,g,symRate_pos n]

lemma poisson_zero_parameter (P : ℕ → Prop) : poissonEvent 0 P = ind (P 0) := by
  rw [poissonEvent,tsum_eq_single 0]
  · simp [poissonMass]
  · intro k h
    simp [poissonMass,zero_pow h]

lemma law_const_event (d : Bool) (n : ℕ) (p : ℝ) (a : Prop) :
    law d n p (fun _ => a) = ind a := by
  by_cases h : a
  · simp [law,h,ind,prob,avg,norm_wt]
  · simp [law,h,ind,prob,avg]

lemma RateOrder.autCount_direct (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p ≤ 1/2) (hd : 99/100*L n ≤ trialMean d n p) (P : ℕ → Prop) :
    |law d n p (fun R => P (autCount R)) -
      poissonEvent (isoTarget d n p) (fun k => P (k.factorial))| ≤ 5*symRate n := by
  have c := Set.Ioo_subset_Icc_self hp
  rcases le_total (n*p) (24*L n) with e|e
  · have g : RateRange d n p := ⟨o.size,o.large,hp,e⟩
    have v := g.tv_target hd (fun k => P (k.factorial))
    have a := law_fault_le (n:=n) d c (fun R => P (autCount R)) (fun R => P (NumIsolates R).factorial)
      MovesNonisolated (fun _ _ k => by rw [autCount_eq k])
    exact ((abs_sub_le _ _ _).trans (add_le_add (a.trans (o.moves_rate hp h hd)) v)).trans
      (le_of_eq (by ring))
  · have a := law_fault_le (n:=n) d c (fun R => P (autCount R)) (fun _ => P 1)
      (fun R => ¬Asym R) (fun _ _ k => by rw [asym_autCount (not_not.mp k)])
    rw [law_const_event] at a
    have b : law d n p (fun R => ¬Asym R) ≤ 2*symRate n := by
      simpa only [law,prob_not] using o.asym_late d hp h e
    have g := poissonEvent_lip (isoTarget_pos d n p).le (le_refl (0:ℝ)) (fun k => P (k.factorial))
    rw [poisson_zero_parameter,Nat.factorial_zero,sub_zero,abs_of_pos (isoTarget_pos d n p),
      abs_sub_comm] at g
    have v : isoTarget d n p ≤ symRate n := exp_le_exp.mpr
      (by linarith only [trial_lower d n hp.1.le,o.pos,e])
    exact ((abs_sub_le _ _ _).trans (add_le_add (a.trans b) (g.trans v))).trans
      (by linarith only [symRate_pos n])

end RT
