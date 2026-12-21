module

public import RandomThresholds.Curves

@[expose] public section

noncomputable section
namespace RT
open Finset Filter Topology Real

structure Bounds (a u r : ℝ) : Prop where
  nn : 0 ≤ r
  fst : r ≤ a
  snd : r ≤ u
  low : a + u - 1 ≤ r

variable {n : ℕ} {p : ℝ}

lemma joint {E : Type*} (s : Finset E) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (a u r : Finset E → Prop) (h : ∀ t, r t ↔ a t ∧ u t) :
    Bounds (prob s p a) (prob s p u) (prob s p r) := by
  rw [prob_congr s p (A := r) (B := fun t => a t ∧ u t) (fun t _ => h t)]
  exact ⟨(prob_bounds s p hp _).1, prob_mono s p hp (fun _ _ e => e.1),
    prob_mono s p hp (fun _ _ e => e.2), prob_and_ge s p hp _ _⟩

theorem law_bounds (d : Bool) (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Bounds (law d n p Asym) (law d n p Core) (law d n p Rigid) :=
  joint _ hp _ _ _ (fun _ => rigid_iff)

lemma core_full (d : Bool) (n : ℕ) : Core (net d (edges d n)) :=
  core_of_tournament_cover net_loop (fun _ _ ne => Or.inl (net_full d ne))

lemma full_mass (d : Bool) (n : ℕ) (p : ℝ) :
    prob (edges d n) p (fun t => Core (net d t) ∧ t ≠ edges d n) =
      law d n p Core - p^(edges d n).card := by
  have e : prob (edges d n) p (fun t => t = edges d n) = p^(edges d n).card := by
    rw [prob_atom _ _ (Subset.refl _)]
    simp [wt]
  rw [← e]
  unfold law prob avg
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  by_cases h : t = edges d n
  · subst t; simp [ind,core_full]
  · by_cases hc : Core (net d t) <;> simp [h,hc,ind,Ne]

theorem graph_bounds (hn : 2 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Bounds (law false n p Asym) (law false n p Core - p^(n.choose 2))
      (law false n p Rigid) := by
  rw [← edges_G, ← full_mass]
  apply joint _ hp
  intro t
  rw [rigid_iff]
  refine ⟨fun h => ⟨h.1,h.2,?_⟩,fun h => ⟨h.1,h.2.1⟩⟩
  intro he
  subst t
  exact complete_not_asym net_loop (net_full false) (x := (⟨0,by omega⟩ : Fin n))
    (y := ⟨1,by omega⟩) (by simp) h.1

def Valid (p : ℕ → ℝ) := ∀ n, p n ∈ Set.Ioo (0:ℝ) 1
lemma Valid.closed {p : ℕ → ℝ} (h : Valid p) (n : ℕ) : p n ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(h n).1.le,(h n).2.le⟩

def z (p : ℕ → ℝ) (n : ℕ) := (n:ℝ) * min (p n) (1-p n)
def x (p : ℕ → ℝ) (n : ℕ) := 2*(n:ℝ)*p n - K n
def t (p : ℕ → ℝ) (n : ℕ) := (n:ℝ)*(1-p n)
def y (p : ℕ → ℝ) (n : ℕ) := 2*t p n - L n

structure Marginals (p : ℕ → ℝ) : Prop where
  ga : Approx (fun n => law false n (p n) Asym) (fun n => A (z p n - L n))
  da : Approx (fun n => law true n (p n) Asym) (fun n => A (2*z p n - L n))
  gu : Approx (fun n => law false n (p n) Core) (fun n => F (z p n - K n) + p n^(n.choose 2))
  du : Approx (fun n => law true n (p n) Core) (fun n => F (x p n) * Dcore (t p n))

structure Formulas (p : ℕ → ℝ) : Prop extends Marginals p where
  gr : Approx (fun n => law false n (p n) Rigid) (fun n => F (z p n - K n))
  dr : Approx (fun n => law true n (p n) Rigid) (fun n => F (x p n) * A (y p n))

def MainTheorem : Prop := ∀ p, Valid p → Formulas p

lemma log_top : Tendsto L atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
lemma ll_top : Tendsto (fun n => log (L n)) atTop atTop := tendsto_log_atTop.comp log_top

lemma eventual_gap (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ (n:ℝ) - K n ∧ C ≤ (n:ℝ) - L n := by
  filter_upwards [log_top.eventually (eventually_gt_atTop 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*C+4*log 4)),
    eventually_gt_atTop 0] with n h h' hn
  change 1 < L n at h
  change 2*C + 4*log 4 ≤ (n:ℝ) at h'
  have a := log_le_sub_one_of_pos (show (0:ℝ) < n/4 by positivity)
  rw [log_div (by positivity) (by norm_num)] at a
  change L n - _ ≤ _ at a
  have b := log_le_sub_one_of_pos (show 0 < L n by linarith)
  unfold K
  constructor <;> linarith

lemma Approx.close {f g : ℕ → ℝ} (h : Approx f g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, -ε < f n - g n ∧ f n - g n < ε := by
  simpa only [Real.dist_eq,sub_zero,abs_lt] using Metric.tendsto_nhds.mp h ε he

lemma near_one {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 1)) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℝ, ∀ a ≥ M, 1-ε < f a :=
  eventually_atTop.mp (hf.eventually (lt_mem_nhds (show 1-ε < 1 by linarith)))

lemma near_zero {f : ℝ → ℝ} (hf : Tendsto f atBot (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℝ, ∀ a ≤ M, f a < ε := eventually_atBot.mp (hf.eventually (gt_mem_nhds he))

end RT
