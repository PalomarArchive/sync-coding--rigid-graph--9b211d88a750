module

public import RandomThresholds.DegreeWindow

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma F_unit (x : ℝ) : F x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)⟩

lemma RateOrder.F_upper_tail (o : RateOrder n) {D : ℝ} (h : 3*L n ≤ D) :
    1-F (D-K n) ≤ 1/(n:ℝ) := by
  have b : exp (-(D-K n)) ≤ 1/(n:ℝ) := by
    rw [← exp_log_inv (by have := o.size;omega)]
    exact exp_le_exp.mpr (by linarith [o.loggap])
  rw [F]
  linarith only [b,add_one_le_exp (-exp (-(D-K n)))]

lemma RateOrder.empty_tiny (o : RateOrder n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hd : 99/100*L n ≤ n*p) : (1-p)^(n.choose 2) ≤ 1/(n:ℝ) := by
  apply (pow_absent hp _).trans
  rw [← exp_log_inv (by have := o.size;omega),exp_le_exp,Nat.cast_choose_two]
  have g : (100:ℝ) ≤ n := by exact_mod_cast o.size
  linarith only [mul_le_mul_of_nonneg_left g (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hp.1),
    hd,o.pos]

lemma RateOrder.high_degree (o : RateOrder n) (d : Bool) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hd : 24*L n ≤ n*p) : lowMean d n p ≤ 1/(n:ℝ) := by
  have s := o.size
  have t : (100:ℝ) ≤ n := by exact_mod_cast s
  have r := o.hn
  have m : (n:ℝ)-1 ≤ ↑(b d * (n-1)) ∧ (↑(b d * (n-1)):ℝ) ≤ 2*n := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    constructor <;> nlinarith [(b_range d).1,(b_range d).2]
  have a (k : ℕ) (hk : (n:ℝ)-2 ≤ k) : (1-p)^k ≤ (1/(n:ℝ))^4 := by
    apply (pow_absent hp k).trans
    rw [← exp_log_inv (by omega),← exp_nat_mul,exp_le_exp]
    norm_num
    linarith only [mul_le_mul_of_nonneg_left hk hp.1,hp.2,hd,o.large]
  have g := a (b d*(n-1)) (by linarith [m.1])
  have v : 1 ≤ b d*(n-1) := by cases d <;> simp [b] <;> omega
  have w := a (b d*(n-1)-1) (by rw [Nat.cast_sub v,Nat.cast_one]; linarith [m.1])
  have e := (mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (b d*(n-1))) hp.2).trans m.2
  unfold lowMean lowMass oneMass
  have := hp.1
  apply (mul_le_mul_of_nonneg_left (add_le_add g
    (mul_le_mul e w (pow_nonneg (sub_nonneg.mpr hp.2) _) (by positivity))) r.le).trans
  field_simp
  nlinarith

lemma twoPlus_markov (d : Bool) (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    1-lowMean d n p ≤ prob (edges d n) p (twoPlus d) := by
  have e : prob (edges d n) p (fun u => ¬ J d u = 0) ≤ leafMean d n p := by
    rw [← leaf_mean]
    apply avg_mono _ _ hp
    intro u _
    by_cases h : J d u = 0
    · simp [ind,h]
    · simp [ind,h,show 1 ≤ J d u from Nat.one_le_iff_ne_zero.mpr h]
  rw [prob_not _ _ (fun u => J d u = 0)] at e
  have g := no_isolate_lower d n hp
  unfold law at g
  rw [lowMean_eq]
  have t := prob_and_ge (edges d n) _ hp (fun u => J d u = 0)
    (fun u => NumIsolates (net d u) = 0)
  simp_rw [← twoPlus_iff] at t
  linarith only [e,g,t]

lemma RateOrder.degree_pair (o : RateOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hd : 99/100*L n ≤ trialMean d n p) :
    |prob (edges d n) p (twoPlus d) - F (trialMean d n p-K n)| ≤ 11*slowRate n ∧
    |prob (edges d n) p (fun u => J d u = 0) - F (trialMean d n p-K n)| ≤ 11*slowRate n := by
  rcases le_total (n*p) (24*L n) with h|h
  · exact RateRange.window_pair ⟨o.size,o.large,hp,h⟩ o hd
  have c := Set.Ioo_subset_Icc_self hp
  have f := o.F_upper_tail (D:=trialMean d n p) (by linarith [trial_lower d n c.1,o.pos])
  have a := (F_unit (trialMean d n p-K n)).2
  have b := twoPlus_markov d n c
  have r := o.high_degree d c h
  have g : prob (edges d n) p (twoPlus d) ≤ prob (edges d n) p (fun u => J d u = 0) :=
    prob_mono _ _ c fun _ _ hu => (twoPlus_iff.mp hu).1
  have w := (prob_bounds (edges d n) _ c (fun u => J d u = 0)).2
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [f,a,b,r,g,w,o.inv,o.small,o.scale,o.slow_pos]

end RT
