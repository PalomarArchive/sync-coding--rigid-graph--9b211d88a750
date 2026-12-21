module

public import RandomThresholds.DampedMean

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ}

theorem mean_damped_bound (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |pairMean n p - mu (n*(1-p))| ≤
      ((n*(1-p))^2+4*(n*(1-p))^3+2*(n*(1-p))^4)/n * exp (-(n*(1-p)/2)) := by
  have ha : endpointProb n p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨pow_nonneg hp.1 _,pow_le_one₀ hp.1 hp.2⟩
  have hb : exp (-2*(n*(1-p))) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp.2)))⟩
  obtain ⟨u,v⟩ := endpoint_damp hn hp
  have e := (qualifying_lip ha hb).trans v
  have l : |qualifying (endpointProb n p)| ≤ exp (-(n*(1-p)/2)) := by
    apply le_trans _ u
    rw [qualifying,abs_le]
    constructor <;> nlinarith [ha.1,ha.2]
  rw [mean_identity]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (show 0 ≤ (n:ℝ)*(1-p)^2 by positivity)]
  apply (add_le_add (mul_le_mul_of_nonneg_left e (sq_nonneg _))
    (mul_le_mul_of_nonneg_left l (by positivity))).trans
  exact le_of_eq (by field_simp; ring)

lemma damped_pair_cost (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (n.choose 2:ℝ)*(4*(attenuation n p*interaction n (1-p) 4)+2*(pairProb n p)^2) ≤
      couplingCost (n*(1-p))/n * attenuation n p := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hq := sub_nonneg.mpr hp.2
  have ht : 0 ≤ attenuation n p := (damped_budget hn hp).positive
  have c : (n.choose 2:ℝ) ≤ (n:ℝ)^2/2 := by rw [Nat.cast_choose_two]; linarith
  obtain ⟨l,r⟩ := pairProb_bounds n hp
  have h : pairProb n p ≤ attenuation n p*(1-p)^2 := by
    have he : (⟨0,by omega⟩,⟨1,by omega⟩) ∈ edges false n := by simp [edges]
    exact damped_marginal hn hp he
  have e : (pairProb n p)^2 ≤ attenuation n p * (n*(1-p)^4) := by
    rw [sq]
    apply (mul_le_mul h r l (by positivity)).trans
    rw [mul_assoc,← pow_add]
    gcongr
    exact le_mul_of_one_le_left (by positivity) hn'
  apply (mul_le_mul c (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left e zero_le_two))
    (by unfold interaction; positivity) (by positivity)).trans
  exact le_of_eq (by unfold couplingCost interaction; field_simp; ring)

theorem damped_tv_exact (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) (P : ℕ → Prop) :
    |law true n p (fun R => P (Z R)) - poissonEvent (pairMean n p) P| ≤
      couplingCost (n*(1-p))/n * attenuation n p := by
  have ha : 0 ≤ pairMean n p := mul_nonneg (Nat.cast_nonneg _) (pairProb_bounds n hp).1
  apply le_trans _ (damped_pair_cost hn hp)
  apply le_of_tendsto ((tendsto_const_nhds (x := law true n p (fun R => P (Z R)))).sub
    (poissonCut_limit ha P)).abs
  filter_upwards [eventually_gt_atTop (edges false n).card] with m hm
  have g := pair_poisson_cut_scaled (damped_budget hn hp) hp (Subset.refl (edges false n)) m hm P
  rw [edges_G] at g
  exact g

def dampedCost (t : ℝ) := (t^2+4*t^3+20*t^4+32*t^5)*exp (-(t/2))

theorem damped_tv (hn : 8 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) (P : ℕ → Prop) :
    |law true n p (fun R => P (Z R)) - poissonEvent (mu (n*(1-p))) P| ≤
      dampedCost (n*(1-p))/n := by
  have b : 0 ≤ pairMean n p := mul_nonneg (Nat.cast_nonneg _) (pairProb_bounds n hp).1
  have d := mu_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hp.2))
  have e := (poissonEvent_lip b d P).trans (mean_damped_bound hn hp)
  apply (abs_sub_le _ (poissonEvent (pairMean n p) P) _).trans
  apply (add_le_add (damped_tv_exact hn hp P) e).trans
  exact le_of_eq (by unfold couplingCost attenuation dampedCost; ring)
end RT
