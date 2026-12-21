module

public import RandomThresholds.MarkedCore

@[expose] public section
noncomputable section
namespace RT
open Real Finset Filter Topology
open scoped Classical

variable {n : ℕ} {p : ℝ} {d : Bool}

lemma PowerOrder.coreIso_dense (o : PowerOrder n) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h : p < 1/2) (P : ℕ → Prop) :
    |coreIsoLaw n (1-p) P - coreIsoTarget n (1-p) P| ≤ 91*powerCost n := by
  have c := Set.Ioo_subset_Icc_self hp
  rw [coreIsoTarget,sub_sub_cancel,graphShift,ite_eq_right (by linarith : ¬1-p ≤ 1/2),
    min_eq_right (by linarith : p ≤ 1-p)]
  by_cases v : n*p < 99/100*L n
  · rw [transition,ite_eq_left v,zero_mul,zero_add]
    exact (o.coreIso_early (flip_open hp) (by rw [sub_sub_cancel]; exact v.le) P).trans
      (by linarith only [power_sym n,power_pos n])
  push Not at v
  have a := common_mark_bound (s:=edges false n) c
    (fun u => Core (Comp (net false u))) (fun u => J false u = 0)
    (fun u => P (NumIsolates (net false u))) (by
      intro u hu hc
      rw [← net_comp] at hc
      have g := graph_core_complement hc
      rwa [Finset.sdiff_sdiff_eq_self hu] at g)
  change |law false n p (fun R => Core (Comp R) ∧ P (NumIsolates R)) - _| ≤
    _ - law false n p (fun R => Core (Comp R)) at a
  rw [← coreIso_flip,law_comp] at a
  have e := abs_le.mp a
  have y := (abs_le.mp (o.complement_core hp h.le)).1
  have z := (abs_le.mp (o.power_pair (d:=false) hp (by rwa [trial_G])).2).2
  rw [trial_G] at z
  have w := abs_le.mp (o.no_leaves_tv hp v P)
  have j := pow_nonneg (flip_open hp).1.le (n.choose 2)
  have k := mul_le_of_le_one_right j (ind_unit (P n)).2
  have m := mul_nonneg j (ind_unit (P n)).1
  rw [abs_le]
  constructor <;> linarith only [e.1,e.2,y,z,w.1,w.2,j,k,m,o.empty_tiny c v,
    o.inv,power_sym n,power_pos n]

end RT
