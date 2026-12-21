module

public import RandomThresholds

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi

/-!
# The probability limits of a random graph or digraph being asymmetric, unretractive, or rigid

Da Zhao and Tianxiao Zhao, main.tex. The four targets follow Theorems 1.1,
1.2, 4.1 and 4.2. Each graph uses one independent key per unordered pair.
In the loopless digraph the two possible directions are separate keys.
The flag is false for graphs and true for digraphs.
-/

@[expose] public section
noncomputable section
namespace RandomNetworks
open Real Filter Topology Function Finset
open scoped Classical

/-- A binary relation on the n labelled vertices. -/
abbrev Rel (n : ℕ) := Fin n → Fin n → Prop

variable {n : ℕ}

/-- Endomorphisms preserve all ordered incidences. -/
def Endo (R : Rel n) (f : Fin n → Fin n) :=
  ∀ ⦃i j⦄, R i j → R (f i) (f j)

/-- The only bijective endomorphism is the identity. -/
def Asymmetric (R : Rel n) := ∀ f, Endo R f → Bijective f → f = id

/-- Every endomorphism is injective. -/
def Unretractive (R : Rel n) := ∀ f, Endo R f → Injective f

/-- Both properties must hold in the same realization. -/
def Rigid (R : Rel n) := Asymmetric R ∧ Unretractive R

/-- Ordered off-diagonal pairs for digraphs and one key i < j per unordered pair for graphs. -/
def keys (d : Bool) (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun e => if d then e.1 ≠ e.2 else e.1 < e.2

/-- Interpret a set of keys as a loopless relation, symmetrizing only in graph mode. -/
def relation (d : Bool) (s : Finset (Fin n × Fin n)) : Rel n :=
  fun i j => i ≠ j ∧ (if d then (i,j) else (min i j,max i j)) ∈ s

/-- Sum the Bernoulli weights of all subsets satisfying the event.
The two directions of a digraph pair have independent keys. -/
def probability (d : Bool) (n : ℕ) (r : ℝ) (E : Rel n → Prop) : ℝ :=
  ∑ s ∈ (keys d n).powerset,
    (r^s.card * (1-r)^((keys d n).card-s.card)) *
      (if E (relation d s) then 1 else 0)

/-- Gumbel distribution function. -/
def F (x : ℝ) := exp (-exp (-x))

/-- Probability of at most one point for a Poisson variable of mean exp(-x). -/
def A (x : ℝ) := (1+exp (-x))*F x

/-- Limiting obstruction intensity at the dense digraph endpoint. -/
def mu (t : ℝ) := t^2*(exp (-2*t)-exp (-4*t)/2)

def L (n : ℕ) := log (n:ℝ)
def K (n : ℕ) := L n + log (L n)
def z (p : ℕ → ℝ) (n : ℕ) := (n:ℝ) * min (p n) (1-p n)
def nq (p : ℕ → ℝ) (n : ℕ) := (n:ℝ) * (1-p n)
def nSqQ (p : ℕ → ℝ) (n : ℕ) := (n:ℝ)^2 * (1-p n)
def Valid (p : ℕ → ℝ) := ∀ n, 0 < p n ∧ p n < 1

/-- Rows for offsets tending to minus infinity, a real c and plus infinity. -/
def threeLimits (P x : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  (Tendsto x atTop atBot → Tendsto P atTop (𝓝 0)) ∧
  (∀ c, Tendsto x atTop (𝓝 c) → Tendsto P atTop (𝓝 (f c))) ∧
  (Tendsto x atTop atTop → Tendsto P atTop (𝓝 1))

/-- Table 1, all six asymmetry rows. -/
def asymmetryTable (p : ℕ → ℝ) : Prop :=
  threeLimits (fun n => probability false n (p n) Asymmetric) (fun n => z p n-L n) A ∧
  threeLimits (fun n => probability true n (p n) Asymmetric) (fun n => 2*z p n-L n) A

/-- Table 2, including the separate completeness window for dense graphs. -/
def unretractivenessTable (p : ℕ → ℝ) : Prop :=
  let g := fun n => probability false n (p n) Unretractive
  let d := fun n => probability true n (p n) Unretractive
  let sparse := ∀ᶠ n in atTop, p n ≤ 1/2
  let dense := ∀ᶠ n in atTop, 1/2 ≤ p n
  let y := fun n => nq p n-K n
  (sparse → threeLimits g (fun n => n*p n-K n) F) ∧
  (dense →
    (Tendsto y atTop atTop → Tendsto g atTop (𝓝 1)) ∧
    (∀ c, Tendsto y atTop (𝓝 c) → Tendsto g atTop (𝓝 (F c))) ∧
    (Tendsto y atTop atBot → Tendsto (nSqQ p) atTop atTop → Tendsto g atTop (𝓝 0)) ∧
    (∀ a : ℝ, 0 ≤ a → Tendsto (nSqQ p) atTop (𝓝 a) →
      Tendsto g atTop (𝓝 (exp (-a/2))))) ∧
  (sparse → threeLimits d (fun n => 2*n*p n-K n) F) ∧
  (dense →
    (Tendsto (nq p) atTop atTop → Tendsto d atTop (𝓝 1)) ∧
    (∀ c : ℝ, 0 < c → Tendsto (nq p) atTop (𝓝 c) → Tendsto d atTop (𝓝 (exp (-mu c)))) ∧
    (Tendsto (nq p) atTop (𝓝 0) → Tendsto d atTop (𝓝 1)))

/-- Table 3. The dense digraph uses A with the shift L. -/
def rigidityTable (p : ℕ → ℝ) : Prop :=
  let d := fun n => probability true n (p n) Rigid
  threeLimits (fun n => probability false n (p n) Rigid) (fun n => z p n-K n) F ∧
  ((∀ᶠ n in atTop, p n ≤ 1/2) → threeLimits d (fun n => 2*n*p n-K n) F) ∧
  ((∀ᶠ n in atTop, 1/2 ≤ p n) → threeLimits d (fun n => 2*nq p n-L n) A)

/-- The minimizing offset and its value are enclosed by rational bounds.
The displayed sequence attains this minimum on the dense side eventually. -/
def denseMinimum : Prop :=
  ∃ s : ℝ, s ∈ Set.Ioo 1.067110014815 1.067110014816 ∧
    1-s+(s-1/2)*exp (-2*s) = 0 ∧
    exp (-mu s) ∈ Set.Ioo 0.880927572210 0.880927572213 ∧
    (∀ t, 0 ≤ t → t ≠ s → exp (-mu s) < exp (-mu t)) ∧
    (∀ p : ℕ → ℝ, Valid p → (∀ᶠ n in atTop, 1/2 ≤ p n) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, exp (-mu s)-ε < probability true n (p n) Unretractive) ∧
    Tendsto (fun n => probability true n (if 0 < s ∧ s < n then 1-s/n else 1/2) Unretractive)
      atTop (𝓝 (exp (-mu s)))

/-! ## Section 4. Finer error estimate -/

def r (n : ℕ) (w : ℝ) := (K n+w)/n
def u (n : ℕ) (w : ℝ) := 2*(r n w/2)-(r n w/2)^2
def m₀ (n : ℕ) (p : ℝ) := (n:ℝ)*(1-p)^(n-1)
def m₁ (n : ℕ) (p : ℝ) := (n:ℝ)*((↑(n-1 : ℕ)*p)*(1-p)^(n-2))
def M (n : ℕ) (p : ℝ) := m₀ n p + m₁ n p

/-- Degree counts in the undirected graph. -/
def verticesOfDegree (R : Rel n) (k : ℕ) :=
  (univ.filter (fun i => (univ.filter (R i)).card = k)).card

def poisson (a : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑' i, (if P i then (1:ℝ) else 0) * (exp (-a)*(a^i/i.factorial))

def productPoisson (a b : ℝ) (P : ℕ → ℕ → Prop) : ℝ :=
  ∑' i, (exp (-a)*(a^i/i.factorial)) * poisson b (P i)

/-- Bounds for every event, equivalently for the supremum over events. -/
def degreeBounds (n : ℕ) (p C : ℝ) : Prop :=
  (∀ P : ℕ → ℕ → Prop,
    |probability false n p (fun R => P (verticesOfDegree R 0) (verticesOfDegree R 1)) -
      productPoisson (m₀ n p) (m₁ n p) P| ≤ 270*exp (C+5)^2*(L n/n)) ∧
  (∀ Q : ℕ → Prop,
    |probability false n p (fun R => Q (verticesOfDegree R 0)) -
      poisson (m₀ n p) Q| ≤ 10*exp (C+5)^2/(n*L n))

private lemma asym_eq : @Asymmetric n = @RT.Asym (Fin n) := by
  funext R
  apply propext
  constructor
  · exact fun h f a => h f (fun _ _ e => (a.2 _ _).mpr e) a.1
  exact fun h f e b => h f (RT.inj_auto e b.1)

private lemma rigid_eq : @Rigid n = @RT.Rigid (Fin n) := by
  funext R
  unfold Rigid
  rw [asym_eq]
  exact propext RT.rigid_iff.symm

private lemma y_sparse {p : ℕ → ℝ} (hs : ∀ᶠ n in atTop, p n ≤ 1/2) :
    Tendsto (RT.y p) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [hs,RT.eventual_gap a] with n h e
  unfold RT.y RT.t
  linarith only [e.2,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)]

private lemma all_tables (p : ℕ → ℝ) (hp : Valid p) :
    asymmetryTable p ∧ unretractivenessTable p ∧ rigidityTable p := by
  have c := RT.manuscript_criteria (p:=p) hp
  have h := RT.manuscript_windows (p:=p) hp
  unfold asymmetryTable unretractivenessTable rigidityTable
  simp only [asym_eq,rigid_eq]
  refine ⟨⟨⟨c.graph_asym.2.mpr,h.asymG,c.graph_asym.1.mpr⟩,
    ⟨c.digraph_asym.2.mpr,h.asymD,c.digraph_asym.1.mpr⟩⟩,?_,?_⟩
  · exact ⟨fun s => ⟨(h.sparseG s).ends.2.mpr,(h.sparseG s).window,(h.sparseG s).ends.1.mpr⟩,
      fun d => ⟨h.denseGAbove d,h.denseGWindow d,h.denseGZero d,fun a _ => h.completeWindow a⟩,
      fun s => ⟨(h.sparseD s).ends.2.mpr,(h.sparseD s).window,(h.sparseD s).ends.1.mpr⟩,
      fun d => ⟨h.denseDLarge d,fun a _ => h.denseDFinite a,h.denseDZero⟩⟩
  refine ⟨⟨c.graph_rigid.2.mpr,h.rigidG,c.graph_rigid.1.mpr⟩,?_,?_⟩
  · intro s
    exact ⟨fun e => c.digraph_rigid.2.mpr
        (tendsto_atBot_mono (fun n => min_le_left (RT.x p n) (RT.y p n)) e),
      h.rigidSparseD,fun e => c.digraph_rigid.1.mpr (RT.min_to_top e (y_sparse s))⟩
  intro d
  exact ⟨fun e => c.digraph_rigid.2.mpr
      (tendsto_atBot_mono (fun n => min_le_right (RT.x p n) (RT.y p n)) e),
    h.rigidDenseD,fun e => c.digraph_rigid.1.mpr (RT.min_to_top (RT.x_dense d) e)⟩

private lemma zero_mean (n : ℕ) (z : ℝ) : RT.meanIso false n z = m₀ n z := by
  simp [RT.meanIso,RT.isoProb,RT.b,m₀]

private lemma one_mean (n : ℕ) (z : ℝ) : RT.leafMean false n z = m₁ n z := by
  simp [RT.leafMean,RT.oneMass,RT.b,m₁,Nat.sub_sub]

private lemma total_mean (n : ℕ) (z : ℝ) : RT.lowMean false n z = M n z := by
  rw [RT.lowMean_eq,zero_mean,one_mean]; rfl

private lemma counts (s : Finset (Fin n × Fin n)) :
    verticesOfDegree (RT.net false s) 0 = RT.NumIsolates (RT.net false s) ∧
    verticesOfDegree (RT.net false s) 1 = RT.J false s := by
  constructor
  · unfold verticesOfDegree RT.NumIsolates
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and,card_eq_zero,filter_eq_empty_iff,RT.Isolate]
    constructor
    · intro h j
      exact ⟨@h j trivial,fun hj => @h j trivial
        (RT.net_symm j i hj)⟩
    exact fun h j _ => (h j).1
  · change (univ.filter (fun i => (RT.nbrs (RT.net false s) i).card = 1)).card = _
    simp only [RT.nbrs_hits,RT.J,RT.leaves]

private lemma transfer {z C : ℝ} (h : RT.Short.PoissonBounds n C z) :
    degreeBounds n z C := by
  unfold RT.Short.PoissonBounds RT.countPairLaw RT.law at h
  simp only [zero_mean,one_mean] at h
  constructor
  · intro P
    have a := h.1 P
    have e : probability false n z (fun R => P (verticesOfDegree R 0) (verticesOfDegree R 1)) =
        RT.countPairLaw false n z P := by
      apply RT.prob_congr (s:=RT.edges false n) (p:=z)
        (A:=fun s => P (verticesOfDegree (RT.net false s) 0) (verticesOfDegree (RT.net false s) 1))
      intro s _
      rw [(counts s).1,(counts s).2]
    rw [e]
    exact a
  intro Q
  have e : probability false n z (fun R => Q (verticesOfDegree R 0)) =
      RT.law false n z (fun R => Q (RT.NumIsolates R)) := by
    apply RT.prob_congr (s:=RT.edges false n) (p:=z)
      (A:=fun s => Q (verticesOfDegree (RT.net false s) 0))
    intro s _
    rw [(counts s).1]
  rw [e]
  exact h.2 Q

/-- Theorem 1.1. Six additive o(1) laws for arbitrary parameter sequences. -/
theorem probability_table (p : ℕ → ℝ) (hp : Valid p) :
    Tendsto (fun n => probability false n (p n) Asymmetric - A (z p n-L n)) atTop (𝓝 0) ∧
    Tendsto (fun n => probability true n (p n) Asymmetric - A (2*z p n-L n)) atTop (𝓝 0) ∧
    Tendsto (fun n => probability false n (p n) Unretractive -
      (F (z p n-K n)+(p n)^(n.choose 2))) atTop (𝓝 0) ∧
    Tendsto (fun n => probability true n (p n) Unretractive -
      F (2*n*p n-K n)*exp (-mu (nq p n))) atTop (𝓝 0) ∧
    Tendsto (fun n => probability false n (p n) Rigid - F (z p n-K n)) atTop (𝓝 0) ∧
    Tendsto (fun n => probability true n (p n) Rigid -
      F (2*n*p n-K n)*A (2*nq p n-L n)) atTop (𝓝 0) := by
  simp only [asym_eq,rigid_eq]
  have h := RT.formulas (p:=p) hp
  exact ⟨h.ga,h.da,h.gu,h.du,h.gr,h.dr⟩

/-- Theorem 1.2. All rows of Tables 1–3 and the dense digraph minimum. -/
theorem limiting_probabilities :
    (∀ p, Valid p → asymmetryTable p ∧ unretractivenessTable p ∧ rigidityTable p) ∧
    denseMinimum := by
  exact ⟨all_tables,RT.dense_sharp_digits⟩

/-- Theorem 4.1. Uniform estimates, including both replacements and the F approximation. -/
theorem quantitative_core_windows (a b B : ℝ) :
    ∃ G D E H : ℝ, 0 < G ∧ 0 < D ∧ 0 < E ∧ 0 < H ∧ ∀ᶠ n : ℕ in atTop,
    (∀ w ∈ Set.Icc a b,
      |probability false n (r n w) Unretractive - exp (-M n (r n w))| ≤ G*(L n^3/n) ∧
      |probability true n (r n w/2) Unretractive - exp (-M n (u n w))| ≤ D*(1/√((n:ℝ)*L n)) ∧
      |probability false n (1-r n w) Unretractive - exp (-m₁ n (r n w))| ≤ G*(L n^2/n) ∧
      |probability false n (r n w) Unretractive - exp (-m₁ n (r n w))| ≤ E/L n ∧
      |probability true n (r n w/2) Unretractive - exp (-m₁ n (u n w))| ≤ E/L n ∧
      |probability false n (r n w) Unretractive - F w| ≤ H*(log (L n)/L n) ∧
      |probability true n (r n w/2) Unretractive - F w| ≤ H*(log (L n)/L n) ∧
      |probability false n (1-r n w) Unretractive - F w| ≤ H*(log (L n)/L n)) ∧
    (∀ c ∈ Set.Icc (0:ℝ) B,
      |probability true n (1-c/n) Unretractive - exp (-mu c)| ≤ 27708/n) := by
  let C := |a|+|b|
  refine ⟨RT.Short.graphCost C,RT.Short.directedCost C,RT.Short.directedCost C+RT.Short.cap C,
    RT.Short.limitCost C,RT.Short.graphCost_pos C,RT.Short.directedCost_pos C,
    add_pos (RT.Short.directedCost_pos C) (RT.Short.cap_pos C),
    add_pos (RT.Short.taylor_pos C) (mul_pos (by norm_num) (RT.Short.cap_pos C)),?_⟩
  filter_upwards [RT.Short.four_windows a b B, RT.Short.taylor_windows C] with n h g
  refine ⟨fun w hw => ?_,h.2⟩
  have t := h.1 w hw
  unfold RT.Short.FourBounds at t
  simp only [total_mean,one_mean] at t
  obtain ⟨e₁,e₂,e₃,e₄,e₅⟩ := t
  obtain ⟨x,y,z⟩ := g w (RT.Short.compact_bound hw)
  exact ⟨e₁,e₂,e₃,e₄,e₅,x.2,y.2,z.2⟩

/-- Theorem 4.2. Uniform joint and marginal total variation bounds at r and u. -/
theorem joint_poisson_window (a b : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ w ∈ Set.Icc a b,
      degreeBounds n (r n w) (|a|+|b|) ∧ degreeBounds n (u n w) (|a|+|b|) := by
  filter_upwards [RT.Short.poisson_window (|a|+|b|)] with n h w hw
  obtain ⟨g,d⟩ := h w (RT.Short.compact_bound hw)
  exact ⟨transfer g,transfer d⟩

end RandomNetworks
