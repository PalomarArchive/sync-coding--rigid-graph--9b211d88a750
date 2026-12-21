module

public import RandomThresholds.ShortFrames

@[expose] public section
noncomputable section
namespace RT.Short
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ} {p C w : ℝ}


variable {a : Frame n} {sq : Bool} {u : Finset (Edge n)} {i j : Fin n}

def Frame.spokes (a : Frame n) := a.pair.image (key false a.root)
def Frame.rest (a : Frame n) (sq : Bool) :=
  if sq then a.pair.image (key false a.opp) else inside a.pair

lemma spokes_star (v : a.Valid sq) : a.spokes ⊆ star false a.root := by
  intro e h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  exact key_star (fun g => v.2.1 (g.symm ▸ hy))

lemma rest_inside (v : a.Valid sq) : a.rest sq ⊆ inside (a.verts.erase a.root) := by
  have d : a.pair ⊆ a.verts.erase a.root :=
    subset_erase.mpr ⟨(subset_insert _ _).trans (subset_insert _ _),v.2.1⟩
  cases sq
  · exact inside_mono d
  intro e h
  change e ∈ a.pair.image (key false a.opp) at h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  have ne : a.opp ≠ y := fun g => v.2.2.1 (g.symm ▸ hy)
  have g : a.root ≠ a.opp := v.2.2.2
  exact (key_inside ne).mpr ⟨mem_erase.mpr ⟨g.symm,by simp [Frame.verts]⟩,d hy⟩

lemma star_inside {V : Finset (Fin n)} (h : i ∉ V) : Disjoint (star false i) (inside V) := by
  apply disjoint_left.mpr
  intro e he g
  obtain ⟨_,a,b⟩ := mem_inside.mp g
  rcases (mem_filter.mp he).2 with rfl|rfl <;> contradiction

lemma rest_star (v : a.Valid sq) : Disjoint (star false a.root) (a.rest sq) :=
  (star_inside (notMem_erase _ _)).mono_right (rest_inside v)

lemma spokes_spec (v : a.Valid sq) :
    nbrs (net false u) a.root = a.pair ↔
    a.spokes ⊆ u ∧ Disjoint u (star false a.root \ a.spokes) := by
  constructor
  · intro h
    constructor
    · intro e b
      obtain ⟨j,hj,rfl⟩ := mem_image.mp b
      exact (neigh.mp (h.symm ▸ hj)).2
    apply disjoint_left.mpr
    intro e he g
    obtain ⟨s,d⟩ := mem_sdiff.mp g
    obtain ⟨a₁,a₂⟩ := mem_filter.mp s
    have t : net false u e.1 e.2 := ⟨edge_ne a₁,by rwa [edge_key a₁]⟩
    apply d
    unfold Frame.spokes
    rw [← h]
    rcases a₂ with i|i <;> rw [← i]
    · exact mem_image.mpr ⟨_,neigh.mpr t,edge_key a₁⟩
    · exact mem_image.mpr ⟨_,neigh.mpr (net_symm _ _ t),(key_swap _ _).trans (edge_key a₁)⟩
  rintro ⟨h,g⟩
  ext y
  rw [neigh]
  constructor
  · intro b
    have z : key false a.root y ∈ a.spokes := by
      by_contra d
      exact disjoint_left.mp g b.2 (mem_sdiff.mpr ⟨key_star b.1,d⟩)
    obtain ⟨k,hk,e⟩ := mem_image.mp z
    exact key_inj _ e ▸ hk
  intro e
  exact ⟨fun b => v.2.1 (b.symm ▸ e),h (mem_image_of_mem _ e)⟩

lemma on_spec (v : a.Valid sq) :
    a.On sq u ↔ (a.spokes ∪ a.rest sq) ⊆ u ∧ Disjoint u (star false a.root \ a.spokes) := by
  rw [Frame.On,spokes_spec v,union_subset_iff,and_right_comm]
  cases sq
  · simp [Frame.rest,clique_iff,and_assoc,and_comm]
  have e : a.pair ⊆ nbrs (net false u) a.opp ↔ a.pair.image (key false a.opp) ⊆ u := by
    constructor
    · intro h e g
      obtain ⟨j,hj,rfl⟩ := mem_image.mp g
      exact (neigh.mp (h hj)).2
    exact fun h _ g => neigh.mpr ⟨fun b => v.2.2.1 (b.symm ▸ g),h (mem_image_of_mem _ g)⟩
  simp [Frame.rest,e,and_assoc,and_comm]

lemma on_prob (v : a.Valid sq) (p : ℝ) :
    prob (edges false n) p (a.On sq) = p^length sq * (1-p)^(n-3) := by
  have x := spokes_star v
  have y := rest_star v
  have s := star_sub false a.root
  have z := union_subset (x.trans s) ((rest_inside v).trans (inside_sub _))
  have d : Disjoint (a.spokes ∪ a.rest sq) (star false a.root \ a.spokes) := by
    apply disjoint_left.mpr
    intro e g t
    exact disjoint_left.mp y (mem_sdiff.mp t).1 ((mem_union.mp g).resolve_left (mem_sdiff.mp t).2)
  have c : a.spokes.card = 2 :=
    (card_image_of_injective _ (key_inj _)).trans v.1
  have f : (a.spokes ∪ a.rest sq).card = length sq := by
    rw [card_union_of_disjoint (y.mono_left x),c]
    cases sq <;> simp [length,Frame.rest,inside_card,card_image_of_injective _ (key_inj _),v.1]
  apply (prob_congr _ _ (fun _ _ => on_spec v)).trans
  rw [prob_cylinder _ z (sdiff_subset.trans s) d,f,card_sdiff_of_subset x,
    star_card,c,show b false = 1 from rfl,one_mul,Nat.sub_sub]

lemma mean_count (hn : 3 ≤ n) (sq : Bool) (p : ℝ) :
    (∑ a ∈ frames (univ : Finset (Fin n)) sq, prob (edges false n) p (a.On sq)) = nu sq n p := by
  rw [sum_congr rfl (fun _ h => on_prob (frame_univ.mp h) p),sum_const,nsmul_eq_mul,
    frame_count hn,nu,mul_assoc]

end RT.Short
