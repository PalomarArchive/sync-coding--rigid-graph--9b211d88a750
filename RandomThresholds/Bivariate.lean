module

public import RandomThresholds.MixedEstimate

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {a b ε : ℝ} {E : Type*}

def poissonJoint (a b : ℝ) (P : ℕ → ℕ → Prop) :=
  ∑' k, poissonMass a k * poissonEvent b (P k)

lemma poissonEvent_unit (ha : 0 ≤ a) (P : ℕ → Prop) :
    poissonEvent a P ∈ Set.Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (poissonCut_limit ha P)
    (Eventually.of_forall fun m => poissonCut_bounds m P ha)

lemma poissonJoint_limit (ha : 0 ≤ a) (hb : 0 ≤ b) (P : ℕ → ℕ → Prop) :
    Tendsto (fun m => ∑ k ∈ range m, poissonMass a k * poissonEvent b (P k))
      atTop (𝓝 (poissonJoint a b P)) := by
  have s : Summable (fun k => poissonMass a k * poissonEvent b (P k)) := by
    apply Summable.of_nonneg_of_le _ _ (poisson_total a).summable
    · intro k
      exact mul_nonneg (by unfold poissonMass;positivity) (poissonEvent_unit hb _).1
    · intro k
      exact mul_le_of_le_one_right (by unfold poissonMass;positivity) (poissonEvent_unit hb _).2
  exact s.hasSum.tendsto_sum_nat

lemma avg_poisson_sum (s : Finset E) (p a : ℝ) (Y : Finset E → ℕ) (P : ℕ → ℕ → Prop)
    (m : ℕ) :
    avg s p (fun u => poissonCut m (fun k => P k (Y u)) a) =
      ∑ k ∈ range m, poissonMass a k * prob s p (fun u => P k (Y u)) := by
  unfold poissonCut
  rw [avg_sum s p (range m) (fun k u => ind (P k (Y u))*poissonMass a k)]
  apply sum_congr rfl
  intro k _
  unfold prob avg
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  ring

theorem poisson_mix_tv (s : Finset E) (p : ℝ) (Y : Finset E → ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ ε)
    (g : ∀ Q : ℕ → Prop, |prob s p (fun u => Q (Y u)) - poissonEvent b Q| ≤ ε)
    (P : ℕ → ℕ → Prop) :
    |avg s p (fun u => poissonEvent a (fun k => P k (Y u))) - poissonJoint a b P| ≤ ε := by
  apply le_of_tendsto (((avg_poisson_limit ha s p (fun u k => P k (Y u))).sub
    (poissonJoint_limit ha hb P)).abs)
  apply Eventually.of_forall
  intro m
  rw [avg_poisson_sum s p a Y P,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k ∈ range m, poissonMass a k*ε := by
      apply sum_le_sum
      intro k _
      have hk : 0 ≤ poissonMass a k := by unfold poissonMass;positivity
      rw [← mul_sub,abs_mul,abs_of_nonneg hk]
      exact mul_le_mul_of_nonneg_left (g (P k)) hk
    _ ≤ ε := by
      rw [← sum_mul]
      apply mul_le_of_le_one_left he
      simpa only [poissonCut,ind,ite_true,one_mul] using
        (poissonCut_bounds m (fun _ => True) ha).2

end RT
