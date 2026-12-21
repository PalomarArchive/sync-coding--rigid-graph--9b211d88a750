module

public import RandomThresholds.Bivariate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma leafMean_nonneg (d : Bool) (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ leafMean d n p := by
  have := hp.1
  have := sub_nonneg.mpr hp.2
  unfold leafMean oneMass
  positivity

lemma meanIso_nonneg (d : Bool) (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ meanIso d n p :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hp.2) _)

def countPairLaw (d : Bool) (n : ℕ) (p : ℝ) (P : ℕ → ℕ → Prop) :=
  prob (edges d n) p (fun u => P (NumIsolates (net d u)) (J d u))

theorem joint_count_estimate (d : Bool) (hn : 2 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (P : ℕ → ℕ → Prop) :
    |countPairLaw d n p P - poissonJoint a b P| ≤
      3*starCost d 1 n p + |meanIso d n p-a| + |leafMean d n p-b| := by
  have e := isolate_leaf_decouple d hn hp P
  have t := meanIso_nonneg d n hp
  have g := leafMean_nonneg d n hp
  have l := avg_distance (s:=edges d n) hp
    (f:=fun u => poissonEvent (meanIso d n p) (fun k => P k (J d u)))
    (g:=fun u => poissonEvent a (fun k => P k (J d u)))
    (fun _ => poissonEvent_lip t ha _)
  have r : 0 ≤ starCost d 1 n p := by
    have := hp.1
    unfold starCost
    positivity
  have k := poisson_mix_tv (edges d n) p (J d) ha hb
    (add_nonneg r (abs_nonneg (leafMean d n p-b))) (fun Q =>
      (abs_sub_le _ _ _).trans (add_le_add (leaf_tv d hn hp Q) (poissonEvent_lip g hb Q))) P
  have v := (abs_sub_le _ _ _).trans (add_le_add e l)
  exact ((abs_sub_le _ _ _).trans (add_le_add v k)).trans (le_of_eq (by ring))

/-- Total variation against independent Poisson variables with the exact finite means. -/
theorem joint_count_tv (d : Bool) (hn : 2 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (P : ℕ → ℕ → Prop) :
    |countPairLaw d n p P - poissonJoint (meanIso d n p) (leafMean d n p) P| ≤
      3*starCost d 1 n p := by
  simpa using joint_count_estimate d hn hp (meanIso_nonneg d n hp) (leafMean_nonneg d n hp) P

theorem RateRange.pair_tv (h : RateRange d n p) (o : RateOrder n)
    (hd : 99/100*L n ≤ trialMean d n p) (P : ℕ → ℕ → Prop) :
    |countPairLaw d n p P -
      poissonJoint (isoTarget d n p) (trialMean d n p*isoTarget d n p) P| ≤ 20*symRate n^2 := by
  have a := (isoTarget_pos d n p).le
  have b : 0 ≤ trialMean d n p := by linarith only [hd,o.pos]
  apply (joint_count_estimate d o.order2 (Set.Ioo_subset_Icc_self h.valid) a (mul_nonneg b a) P).trans
  linarith only [h.star_power o hd,(h.mean_iso_power o hd).1,(h.mean_power o hd).1]

end RT
