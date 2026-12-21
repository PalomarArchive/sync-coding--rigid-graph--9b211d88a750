module

public import RandomThresholds.SupportProb

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

variable {r : ℕ → ℝ}

lemma power_approx {u v : ℕ → ℝ} {C : ℝ}
    (h : ∀ᶠ n in atTop, |u n-v n| ≤ C*powerCost n) : Approx u v := by
  have g := (powerCost_log 0).const_mul C
  simp only [pow_zero,one_mul,mul_zero] at g
  rw [Approx,tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) h g

theorem min_one_law (d : Bool) (hp : Valid r) :
    Approx (fun n => law d n (r n) (MinSupport 1)) (fun n => 1-law d n (r n) Core) :=
  power_approx (test_order_eventual.mono fun n o => o.min_one_prob (hp n) d)

theorem min_two_law (d : Bool) (hp : Valid r) :
    Approx (fun n => law d n (r n) (MinSupport 2))
      (fun n => law d n (r n) Core - law d n (r n) Rigid) :=
  power_approx (test_order_eventual.mono fun n o => o.min_two_prob (hp n) d)

theorem graph_min_two (hp : Valid r) :
    Approx (fun n => law false n (r n) (MinSupport 2)) (fun n => r n^(n.choose 2)) := by
  have h := min_two_law false hp
  have a := graph_core hp
  have b := graph_rigid_law hp
  unfold Approx at *
  have v := (h.add a).sub b
  rw [zero_add,sub_zero] at v
  exact v.congr' (Eventually.of_forall fun n => by dsimp only; ring)

theorem digraph_min_two (hp : Valid r) :
    Approx (fun n => law true n (r n) (MinSupport 2))
      (fun n => Dcore (t r n)*(1-A (y r n))) := by
  apply power_approx (C:=303)
  filter_upwards [test_order_eventual] with n o
  have a := abs_le.mp (o.min_two_digraph (hp n))
  have b := mul_pos o.hn (flip_open (hp n)).1
  have g := o.asym_dense_loss b.le
  have v := mul_nonneg (A_unit (2*(n*(1-r n))-L n)).1 (sub_nonneg.mpr (dc_unit b.le).2)
  rw [abs_le]
  unfold y t
  constructor <;> linarith only [a.1,a.2,g,v,power_sym n,power_pos n]

theorem graph_min_two_profile (hp : Valid r) :
    Approx (fun n => L n^2*(law false n (r n) (MinSupport 2)-r n^(n.choose 2)))
      (fun n => covProfile (t r n-K n)) := by
  have a := covCost_zero.const_mul 2
  rw [mul_zero] at a
  rw [Approx,tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ a
  filter_upwards [test_order_eventual] with n o
  have b := mul_le_mul_of_nonneg_left (o.min_two_graph (hp n)) (sq_nonneg (L n))
  rw [← abs_of_nonneg (sq_nonneg (L n)),← abs_mul,abs_of_nonneg (sq_nonneg (L n))] at b
  have g := o.cov_analytic (n*(1-r n)) (δ:=0) ⟨le_rfl,zero_le_one⟩
  dsimp only [t,covCost]
  rw [abs_le] at b g ⊢
  constructor <;> linarith only [b.1,b.2,g.1,g.2,o.slow_pos,
    mul_nonneg (sq_nonneg (L n)) (power_pos n).le]

end RT
