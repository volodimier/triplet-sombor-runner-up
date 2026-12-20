module

public import RunnerUp.Rigid

@[expose] public section

/-!
# Rigidity for triangle-free graphs one edge below the maximum

Cut at the neighborhood of a vertex of maximum degree. If an edge remains
on the other side, every vertex in the neighborhood must miss at least one
endpoint. This forces at least three degree losses when both parts have at
least three vertices.
-/

noncomputable section
namespace RunnerUp
open Finset SimpleGraph TSO

variable {n : ℕ}

private theorem subgraph_eq_of_degrees (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : G ≤ H) (heq : ∀ v, G.degree v = H.degree v) : G = H := by
  refine le_antisymm h ?_
  intro v w hvw
  have he : G.neighborFinset v = H.neighborFinset v :=
    eq_of_subset_of_card_le (fun u hu => (H.mem_neighborFinset v u).mpr
      (h ((G.mem_neighborFinset v u).mp hu))) (heq v).ge
  exact (G.mem_neighborFinset v w).mp (he.symm ▸ (H.mem_neighborFinset v w).mpr hvw)

private theorem triangle_forbidden (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3)
    {x v w : Fin n} (hxv : G.Adj x v) (hxw : G.Adj x w) : ¬ G.Adj v w := by
  have h : G.CliqueFreeOn Set.univ 3 := hG.cliqueFreeOn
  have hu := G.cliqueFreeOn_two.mp (h.of_succ G (Set.mem_univ x))
  exact fun hvw => hu ⟨Set.mem_univ _, hxv⟩ ⟨Set.mem_univ _, hxw⟩ hvw.ne hvw

/-- At deficit one a balanced bipartite majorant contains the original
triangle-free graph for orders at least six. For smaller orders the same
conclusion holds without a deficit assumption, except possibly at order
five when the maximum degree is at most two. -/
theorem dominate_two_rigid (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) :
    ∃ c : Fin n → Fin 2, (∀ v, G.degree v ≤ (multi c).degree v) ∧
      ((∀ v, G.degree v = (multi c).degree v) → G = multi c) ∧
      (Balanced (part c) → (n ≤ 5 ∨ G.edgeFinset.card + 1 = (multi c).edgeFinset.card) →
        G ≤ multi c ∨ (n = 5 ∧ ∀ v, G.degree v ≤ 2)) := by
  obtain ⟨x, _, hmax⟩ := univ.exists_max_image (fun v => G.degree v)
    ⟨⟨0, by omega⟩, mem_univ _⟩
  let c : Fin n → Fin 2 := fun v => if G.Adj x v then 1 else 0
  have hu (v) (hv : G.Adj x v) : G.neighborFinset v ⊆ (multi c).neighborFinset v := by
    intro w hw
    have hvw := (G.mem_neighborFinset v w).mp hw
    have hw' : ¬ G.Adj x w := fun h => triangle_forbidden G hG hv h hvw
    apply ((multi c).mem_neighborFinset v w).mpr
    change c v ≠ c w
    simp [c, hv, hw']
  have hdom (v) : G.degree v ≤ (multi c).degree v := by
    by_cases hv : G.Adj x v
    · exact card_le_card (hu v hv)
    · apply (hmax v (mem_univ _)).trans
      apply card_le_card
      intro w hw
      have hw' := (G.mem_neighborFinset x w).mp hw
      apply ((multi c).mem_neighborFinset v w).mpr
      change c v ≠ c w
      simp [c, hv, hw']
  refine ⟨c, hdom, ?_⟩
  by_cases h : G ≤ multi c
  · exact ⟨subgraph_eq_of_degrees G _ h, fun _ _ => Or.inl h⟩
  rw [le_iff_adj] at h
  push Not at h
  obtain ⟨a, b, hab, hbad⟩ := h
  have ha : ¬ G.Adj x a := fun h => hbad (((multi c).mem_neighborFinset a b).mp
    (hu a h ((G.mem_neighborFinset a b).mpr hab)))
  have hb : ¬ G.Adj x b := fun h => hbad (((multi c).mem_neighborFinset b a).mp
    (hu b h ((G.mem_neighborFinset b a).mpr hab.symm))).symm
  have hloss (u) (hu' : u ∈ G.neighborFinset x) : G.degree u < (multi c).degree u := by
    have hxu := (G.mem_neighborFinset x u).mp hu'
    by_contra! hle
    have he := eq_of_subset_of_card_le (hu u hxu) hle
    have hc (v) (hv : ¬ G.Adj x v) : G.Adj u v := by
      rw [← G.mem_neighborFinset, he, (multi c).mem_neighborFinset]
      change c u ≠ c v
      simp [c, hxu, hv]
    exact triangle_forbidden G hG (hc a ha) (hc b hb) hab
  constructor
  · intro heq
    have hpos : 0 < #(G.neighborFinset x) :=
      lt_of_lt_of_le (card_pos.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab⟩)
        (hmax a (mem_univ _))
    obtain ⟨u, hu'⟩ := card_pos.mp hpos
    exact (ne_of_lt (hloss u hu') (heq u)).elim
  intro hbal hsmall
  have ha' : x ≠ a := by rintro rfl; exact hb hab
  have hb' : x ≠ b := by rintro rfl; exact ha hab.symm
  have hA : 3 ≤ part c 0 := by
    have hsub : ({x,a,b} : Finset (Fin n)) ⊆ univ.filter (fun v => c v = 0) := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [c, ha, hb]
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [ha',hb']), card_pair hab.ne] at hc
    exact hc
  have hU : part c 1 = G.degree x := by
    unfold part degree
    rw [G.neighborFinset_eq_filter]
    congr 1
    ext v
    by_cases h : G.Adj x v <;> simp [c, h]
  have hsize : part c 0 + G.degree x = n := by
    have he : univ.filter (fun v => c v = 0) = univ.filter (fun v => ¬ G.Adj x v) := by
      ext v
      by_cases h : G.Adj x v <;> simp [c, h]
    unfold part degree
    rw [he, G.neighborFinset_eq_filter, add_comm, card_filter_add_card_filter_not, card_univ,
      Fintype.card_fin]
  have hle : G.degree x ≤ 2 := by
    rcases hsmall with hs | he
    · omega
    let L := fun v => (multi c).degree v - G.degree v
    have hlt : ∑ _u ∈ G.neighborFinset x, 1 ≤ ∑ u ∈ G.neighborFinset x, L u :=
      sum_le_sum (fun u hu' => by unfold L; have := hloss u hu'; omega)
    have hsum := hlt.trans (sum_le_sum_of_subset (subset_univ _))
    unfold L at hsum
    rw [sum_const, smul_eq_mul, mul_one, card_neighborFinset_eq_degree,
      sum_tsub_distrib _ (fun v _ => hdom v), sum_degrees_eq_twice_card_edges,
      sum_degrees_eq_twice_card_edges] at hsum
    omega
  have := hbal 0 1
  exact Or.inr ⟨by omega, fun v => (hmax v (mem_univ _)).trans hle⟩

end RunnerUp
