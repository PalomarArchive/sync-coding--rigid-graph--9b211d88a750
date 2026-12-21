module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi

/-!
# The probability limits of a random graph or digraph being asymmetric, unretractive, or rigid

Da Zhao and Tianxiao Zhao, main.tex. The four targets follow Theorems 1.1,
1.2, 4.1 and 4.2. Each graph uses one independent key per unordered pair.
In the loopless digraph the two possible directions are separate keys.
The flag is false for graphs and true for digraphs.
This file is the independent Comparator specification. Only its four
statement holes are intentional. Solution.lean supplies the proofs.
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
  sorry

/-- Theorem 1.2. All rows of Tables 1–3 and the dense digraph minimum. -/
theorem limiting_probabilities :
    (∀ p, Valid p → asymmetryTable p ∧ unretractivenessTable p ∧ rigidityTable p) ∧
    denseMinimum := by
  sorry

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
  sorry

/-- Theorem 4.2. Uniform joint and marginal total variation bounds at r and u. -/
theorem joint_poisson_window (a b : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ w ∈ Set.Icc a b,
      degreeBounds n (r n w) (|a|+|b|) ∧ degreeBounds n (u n w) (|a|+|b|) := by
  sorry

end RandomNetworks
