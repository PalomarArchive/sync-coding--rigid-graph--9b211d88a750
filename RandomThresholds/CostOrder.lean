module

public import RandomThresholds.BandEndpoint

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

/-- Common interface for a numerical error bound on the two bad-retraction events.
The envelope x need not be a function of n. -/
structure CostOrder (n : ℕ) (x : ℝ) : Prop extends TableOrder n where
  sym : symRate n ≤ x
  sharpBand : ∀ p ∈ Set.Icc (0:ℝ) 1, Band n p →
    prob (edges false n) p (fun u => twoPlus false u ∧ ¬Core (net false u)) ≤ x ∧
    prob (edges false n) p (fun u => J false u = 0 ∧ ¬Core (Comp (net false u))) ≤ x
  local_cost : 6*(2^5*localCost n) ≤ x
  denseTest : ∀ p ∈ Set.Icc (1/2:ℝ) 1,
    law true n p (fun R => ¬(Core R ↔ Z R = 0)) ≤ 1731/(n:ℝ)

variable {x : ℝ}

lemma CostOrder.positive (o : CostOrder n x) : 0 < x := (symRate_pos n).trans_le o.sym

lemma CostOrder.inverse (o : CostOrder n x) : 1/(n:ℝ) ≤ x := o.inv.trans o.sym

lemma CostOrder.high_density (o : CostOrder n x) : 27131/(n:ℝ) ≤ x := by
  have e := o.six
  have w := symRate_pos n
  have g := pow_le_pow_left₀ w.le (symRate_small o.large) 5
  apply le_trans _ o.sym
  rw [show (27131:ℝ)/n=27131*(1/(n:ℝ)) by ring]
  linarith only [e,mul_le_mul_of_nonneg_right g w.le,w]

lemma LargeSize.endpoint (h : LargeSize n) : CostOrder n (6*symRate n) :=
  ⟨h.tests.toTableOrder,by linarith [symRate_pos n],h.band_endpoint,
    by linarith only [h.local_price,symRate_pos n],h.dense_agreement⟩

end RT
