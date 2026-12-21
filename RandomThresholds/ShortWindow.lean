module

public import RandomThresholds.RankPoisson

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}


def rate (n : ℕ) (w : ℝ) := (K n+w)/n
def shadow (n : ℕ) (w : ℝ) := 2*(rate n w/2)-(rate n w/2)^2
def cap (C : ℝ) := exp (C+5)

structure Window (n : ℕ) (C w p : ℝ) : Prop where
  big : LargeSize n
  bound : |w| ≤ C
  unit : p ∈ Set.Icc (0:ℝ) 1
  lo : L n ≤ n*p
  hi : n*p ≤ 2*L n
  near : |n*p-(K n+w)| ≤ L n^2/n

lemma scales (h : LargeSize n) {j : ℕ} (hj : j ≤ 33) : L n^j ≤ n :=
  (pow_le_pow_right₀ (by linarith [h.high] : 1 ≤ L n) hj).trans h.growth

lemma big_eventually : ∀ᶠ n : ℕ in atTop, LargeSize n :=
  log_top.eventually (eventually_ge_atTop 1000000000000)

lemma windows (C : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ w : ℝ, |w| ≤ C →
    Window n C w (rate n w) ∧ Window n C w (shadow n w) := by
  filter_upwards [big_eventually, ll_top.eventually (eventually_ge_atTop (C+1))] with n h z
  intro w hw
  have hn := h.size
  have hn' : (0:ℝ) < n := by positivity
  have hh := h.high
  have r : (n:ℝ)*rate n w = K n+w := mul_div_cancel₀ _ hn'.ne'
  have t : log (L n) < 1/2*L n := by linarith [h.ratio]
  change C+1 ≤ log (L n) at z
  have g := abs_le.mp hw
  have e : L n+1 ≤ (n:ℝ)*rate n w ∧ (n:ℝ)*rate n w ≤ 2*L n := by
    rw [r,K]; constructor <;> linarith
  have v : 2*L n ≤ (n:ℝ) := by nlinarith [scales h (j:=2) (by decide)]
  have u : rate n w ∈ Set.Icc (0:ℝ) 1 := by
    constructor <;> apply le_of_mul_le_mul_left _ hn' <;> linarith [e.1,e.2]
  have x : (n:ℝ)*(rate n w/2)^2 ≤ L n^2/n := by
    rw [le_div_iff₀ hn', show (n:ℝ)*(rate n w/2)^2*n = (n*rate n w/2)^2 by ring]
    exact pow_le_pow_left₀ (by linarith [e.1]) (by linarith [e.2]) _
  have a : L n^2/n ≤ 1 := (div_le_one hn').mpr (scales h (by decide))
  have b : |(n:ℝ)*shadow n w-(K n+w)| ≤ L n^2/n := by
    rw [show (n:ℝ)*shadow n w-(K n+w) = -(n*(rate n w/2)^2) by
          unfold shadow; rw [← r]; ring, abs_neg,abs_of_nonneg (by positivity)]
    exact x
  have j := abs_le.mp b
  have d : (n:ℝ)*shadow n w ≤ 2*L n := by
    unfold shadow
    nlinarith [e.2,mul_nonneg hn'.le (sq_nonneg (rate n w/2))]
  refine ⟨⟨h,hw,u,by linarith [e.1],e.2,by rw [r,sub_self,abs_zero]; positivity⟩,
    ⟨h,hw,?_,by linarith [j.1,e.1],d,b⟩⟩
  constructor <;> apply le_of_mul_le_mul_left _ hn' <;> linarith [j.1,e.1]

lemma Window.band (h : Window n C w p) : Band n p := by
  have := h.big.high
  exact ⟨by linarith [h.lo], h.hi.trans (by
    have v : L n^2 ≤ L n^4 := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith)⟩

lemma Window.tail (h : Window n C w p) {j : ℕ} (hj : j ≤ 4) :
    exp (-(((n-j:ℕ):ℝ)*p)) ≤ cap C/(n*L n) := by
  have hn := h.big.size
  have a : L n^2/n ≤ 1 := (div_le_one (by positivity : (0:ℝ)<n)).mpr (scales h.big (by decide))
  rw [← exp_K (by omega),cap,← exp_sub,exp_le_exp,Nat.cast_sub (by omega)]
  have g : (j:ℝ) ≤ 4 := by exact_mod_cast hj
  linarith [(abs_le.mp h.near).1,(abs_le.mp h.bound).1,
    mul_le_of_le_one_right (Nat.cast_nonneg j) h.unit.2]

lemma Window.power (h : Window n C w p) {j : ℕ} (hj : j ≤ 4) :
    (1-p)^(n-j) ≤ cap C/(n*L n) := by
  apply le_trans _ (h.tail hj)
  rw [← mul_neg,exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr h.unit.2) (by linarith [add_one_le_exp (-p)]) _

theorem dense_directed (B : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ c ∈ Set.Icc (0:ℝ) B,
    |law true n (1-c/n) Core-Dcore c| ≤ 27708/n := by
  filter_upwards [big_eventually,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*B))] with n h b
  rintro c ⟨hc,hd⟩
  have := h.size
  have t : c/n ≤ (1/2:ℝ) := (div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr (by linarith)
  have d : 1-c/n ∈ Set.Icc (1/2:ℝ) 1 := ⟨by linarith,sub_le_self _ (by positivity)⟩
  have f : |law true n (1-c/n) Core-Dcore (n*(1-(1-c/n)))| ≤ 27708/n := by
    have v := rank_defect_tv h.high d (fun j => j=0)
    rw [poissonEvent_zero] at v
    simpa only [← core_iff_no_defect,Dcore] using v
  rwa [sub_sub_cancel,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at f

end RT.Short
