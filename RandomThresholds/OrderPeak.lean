module

public import RandomThresholds.DeficitProfile

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {r : ℕ → ℝ} {k : ℕ} {P : ℕ → ℕ → Prop}

theorem uniform_deficit_profile (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1, ∀ d : Bool, ∀ P : ℕ → Prop,
      SmallOrders n P → FirstFactorial P k →
      |L n^k * orderDeficit d n p P - atomProfile k (trialMean d n p-K n)| < ε := by
  filter_upwards [log_top.eventually (eventually_ge_atTop 1000000000000),
    (deficitCost_zero k).eventually (gt_mem_nhds he)] with n h v p hp d Q g a
  exact (LargeSize.deficit_profile h hp g a hk d).trans_lt v

theorem uniform_order_upper (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ Set.Ioo (0:ℝ) 1, ∀ d : Bool, ∀ P : ℕ → Prop,
      SmallOrders n P → FirstFactorial P k →
      |L n^k * orderDeficit d n p P| < poissonMass k k + ε := by
  filter_upwards [uniform_deficit_profile hk he] with n h p hp d Q g a
  have v := abs_lt.mp (h p hp d Q g a)
  have u : atomProfile k (trialMean d n p-K n) ≤ poissonMass k k :=
    poisson_atom_peak (by omega) (exp_pos _)
  rw [abs_lt]
  constructor <;> linarith only [u,v.1,v.2,atomProfile_pos k (trialMean d n p-K n)]

theorem order_profile (hp : Valid r) (hk : 2 ≤ k) (d : Bool)
    (g : ∀ᶠ n in atTop, SmallOrders n (P n) ∧ FirstFactorial (P n) k) :
    Approx (fun n => L n^k * orderDeficit d n (r n) (P n))
      (fun n => atomProfile k (trialMean d n (r n)-K n)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [uniform_deficit_profile hk he,g] with n e a
  rw [Real.dist_eq,sub_zero]
  exact e _ (hp n) d _ a.1 a.2

theorem order_peak_iff (hp : Valid r) (hk : 2 ≤ k) (d : Bool)
    (g : ∀ᶠ n in atTop, SmallOrders n (P n) ∧ FirstFactorial (P n) k) :
    Tendsto (fun n => L n^k * orderDeficit d n (r n) (P n)) atTop (𝓝 (poissonMass k k)) ↔
      Tendsto (fun n => trialMean d n (r n)-K n) atTop (𝓝 (-log k)) :=
  (order_profile hp hk d g).limit.trans (atomProfile_limit_iff (by omega))

theorem factorial_peak_iff (hp : Valid r) (hk : 2 ≤ k) (d : Bool) :
    Tendsto (fun n => L n^k * orderDeficit d n (r n) (· = k.factorial)) atTop
      (𝓝 (poissonMass k k)) ↔
      Tendsto (fun n => trialMean d n (r n)-K n) atTop (𝓝 (-log k)) := by
  apply order_peak_iff (P:=fun _ => (· = k.factorial)) hp hk d
  filter_upwards [smallOrders_eventual (P:=(· = k.factorial))
    (m:=k.factorial) (fun _ e => e.le)] with n a
  exact ⟨a,FirstFactorial.point hk⟩

end RT
