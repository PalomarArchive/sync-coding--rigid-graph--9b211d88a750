module

public import RandomThresholds.JointTests

@[expose] public section
noncomputable section
namespace RT
open Real Filter Topology Set
open scoped Classical

/-- Select a bad parameter separately at each order where one exists. -/
lemma uniform_parameter {P : ℕ → ℝ → Prop}
    (h : ∀ p : ℕ → ℝ, Valid p → ∀ᶠ n in atTop, P n (p n)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ r ∈ Ioo (0:ℝ) 1, P n r := by
  have select (n : ℕ) : ∃ r ∈ Ioo (0:ℝ) 1, P n r → ∀ a ∈ Ioo (0:ℝ) 1, P n a := by
    by_cases g : ∀ a ∈ Ioo (0:ℝ) 1, P n a
    · exact ⟨_,half_valid n,fun _ => g⟩
    push Not at g
    obtain ⟨a,ha,ne⟩ := g
    exact ⟨a,ha,fun e => (ne e).elim⟩
  choose p hp he using select
  exact eventually_atTop.mp ((h p hp).mono fun n hn => he n hn)

def TableWithin (n : ℕ) (r ε : ℝ) : Prop :=
  let z := n*min r (1-r)
  let x := 2*n*r-K n
  let t := n*(1-r)
  |law false n r Asym - A (z-L n)| < ε ∧
  |law true n r Asym - A (2*z-L n)| < ε ∧
  |law false n r Core - (F (z-K n)+r^(n.choose 2))| < ε ∧
  |law true n r Core - F x * Dcore t| < ε ∧
  |law false n r Rigid - F (z-K n)| < ε ∧
  |law true n r Rigid - F x * A (2*t-L n)| < ε

/-- A single order N works for every entry and every parameter in the open interval. -/
theorem uniform_main {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ r ∈ Ioo (0:ℝ) 1, TableWithin n r ε := by
  apply uniform_parameter
  intro p hp
  have h := formulas hp
  filter_upwards [h.ga.close he,h.da.close he,h.gu.close he,h.du.close he,h.gr.close he,
    h.dr.close he] with n a b c d e f
  exact ⟨abs_lt.mpr a,abs_lt.mpr b,abs_lt.mpr c,abs_lt.mpr d,abs_lt.mpr e,abs_lt.mpr f⟩

def JointSuccess {n : ℕ} (R : Network (Fin n)) :=
  LocalAgreement R ∧ (¬Core R → SingleRetraction R)

theorem uniform_tests {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ r ∈ Ioo (0:ℝ) 1, ∀ d : Bool,
      1-ε < law d n r JointSuccess := by
  apply uniform_parameter
  intro p hp
  have e : 1-ε < 1 := sub_lt_self _ he
  filter_upwards [(simultaneous_witness false hp).eventually (lt_mem_nhds e),
    (simultaneous_witness true hp).eventually (lt_mem_nhds e)] with n a b
  rintro (_|_)
  · exact a
  · exact b
end RT
