module

public import Turan.Index

@[expose] public section

/-!
# The runner-up on three vertices

The only three-vertex set contributes once if it spans a path or triangle.
At clique limit two the empty and single-edge graphs tie for second. At
clique limit three the path is the unique runner-up up to isomorphism,
giving an obstruction to every larger uniform gap coefficient.
-/

noncomputable section
namespace RunnerUp
open SimpleGraph Finset
open TripletTuran (index index_eq index_iso)

private theorem full_triple (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj]
    (h₀ : G.Adj 1 0) (h₂ : G.Adj 1 2) :
    index G = Real.sqrt ((G.degree 1 : ℝ)^2 + ((G.degree 0 : ℝ)^2 + (G.degree 2 : ℝ)^2)) := by
  have hall : (univ : Finset (Fin 3)) = {1, 0, 2} := by decide
  have htriples : TSO.connectedTriples G = {univ} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
    · exact (TSO.mem_connectedTriples G).mpr ⟨by simp, 1, 0, 2, h₀, h₂, hall⟩
    · intro s hs
      exact eq_univ_of_card _ (by simpa using ((TSO.mem_connectedTriples G).mp hs).1)
  rw [index_eq, TSO.tso, htriples, sum_singleton, TSO.tripleWeight, hall,
    sum_insert (by decide), sum_insert (by decide), sum_singleton]

/-- The path has degrees 1, 2, 1. -/
theorem path_index : index (turanGraph 3 2) = Real.sqrt 6 := by
  rw [full_triple _ (by decide) (by decide),
    show (turanGraph 3 2).degree 1 = 2 by decide,
    show (turanGraph 3 2).degree 0 = 1 by decide,
    show (turanGraph 3 2).degree 2 = 1 by decide]
  norm_num

/-- The triangle has three degrees equal to two. -/
theorem triangle_index : index (turanGraph 3 3) = 2 * Real.sqrt 3 := by
  rw [full_triple _ (by decide) (by decide),
    show (turanGraph 3 3).degree 1 = 2 by decide,
    show (turanGraph 3 3).degree 0 = 2 by decide,
    show (turanGraph 3 3).degree 2 = 2 by decide]
  norm_num
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity), mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private theorem path_edges : (turanGraph 3 2).edgeFinset.card = 2 := by decide
private theorem triangle_edges : (turanGraph 3 3).edgeFinset.card = 3 := by decide

private theorem zero_if_few_edges (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj]
    (he : G.edgeFinset.card ≤ 1) : index G = 0 := by
  have htriples : TSO.connectedTriples G = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro s hs
    obtain ⟨hc, v, x, y, hx, hy, rfl⟩ := (TSO.mem_connectedTriples G).mp hs
    have same : s(v,x) = s(v,y) :=
      card_le_one_iff.mp he (mem_edgeFinset.mpr hx) (mem_edgeFinset.mpr hy)
    have hxy : x = y := (Sym2.eq_iff.mp same).elim And.right
      (fun h => (hx.ne h.2.symm).elim)
    subst y
    rw [show ({v,x,x} : Finset (Fin 3)) = {v,x} by simp, card_pair hx.ne] at hc
    omega
  rw [index_eq, TSO.tso, htriples, sum_empty]

private theorem triangleFree_if_not_top (G : SimpleGraph (Fin 3)) (hne : G ≠ ⊤) :
    G.CliqueFree 3 := by
  intro s hs
  have hall : s = univ := eq_univ_of_card s (by simpa using hs.card_eq)
  exact hne (isClique_univ.mp (by simpa [hall] using hs.isClique))

/-- The two-edge threshold on three vertices follows from the edge version
of Turán's theorem with its isomorphism characterization. -/
private theorem path_iff (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj]
    (hf : G.CliqueFree 3) :
    Nonempty (G ≃g turanGraph 3 2) ↔ G.edgeFinset.card = 2 := by
  constructor
  · rintro ⟨e⟩
    exact e.card_edgeFinset_eq.trans path_edges
  · intro h
    have hmax : G.IsTuranMaximal 2 := by
      refine ⟨hf, ?_⟩
      intro G' _ hf'
      exact ((isTuranMaximal_turanGraph (n := 3) (r := 2) (by decide)).2 hf').trans
        (le_of_eq (path_edges.trans h.symm))
    exact (isTuranMaximal_iff_nonempty_iso_turanGraph (by decide : 0 < 2)).mp hmax

/-- The full characterization of nonwinners at (n,r)=(3,2).
All and only the graphs with at most one edge are runners-up. -/
theorem three_two (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] (hf : G.CliqueFree 3) :
    (¬ Nonempty (G ≃g turanGraph 3 2)) ↔ G.edgeFinset.card ≤ 1 ∧ index G = 0 := by
  rw [path_iff G hf]
  have hle := (isTuranMaximal_turanGraph (n := 3) (r := 2) (by decide)).2 hf
  rw [path_edges] at hle
  constructor
  · intro h
    have h1 : G.edgeFinset.card ≤ 1 := by omega
    exact ⟨h1, zero_if_few_edges G h1⟩
  · rintro ⟨h1, _⟩
    omega

/-- All admissible nonwinners at clique limit two have score zero and lose √6. -/
theorem three_two_score (G : SimpleGraph (Fin 3)) (hf : G.CliqueFree 3)
    (hne : ¬ Nonempty (G ≃g turanGraph 3 2)) :
    index G = 0 ∧ index (turanGraph 3 2) - index G = Real.sqrt 6 := by
  classical
  have hz := ((three_two G hf).mp hne).2
  exact ⟨hz, by rw [hz, sub_zero, path_index]⟩

private theorem empty_edge_bound (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj]
    (he : G = ⊥) : G.edgeFinset.card ≤ 1 := by
  rw [edgeFinset_eq_empty.mpr he, card_empty]
  decide

/-- The tie is genuine. The empty graph and the complement of the path
have zero and one edge respectively and are not isomorphic. -/
theorem three_two_tie :
    ∃ G H : SimpleGraph (Fin 3), G.CliqueFree 3 ∧ H.CliqueFree 3 ∧
      ¬ Nonempty (G ≃g turanGraph 3 2) ∧ ¬ Nonempty (H ≃g turanGraph 3 2) ∧
      index G = 0 ∧ index H = 0 ∧ ¬ Nonempty (G ≃g H) := by
  let G : SimpleGraph (Fin 3) := ⊥
  let H := (turanGraph 3 2)ᶜ
  have hg : G.CliqueFree 3 := cliqueFree_bot (by decide)
  have hh : H.CliqueFree 3 := by
    apply triangleFree_if_not_top
    intro ht
    have he : H.Adj 0 1 := by rw [ht, top_adj]; decide
    exact (show ¬ H.Adj 0 1 by decide) he
  have eg : G.edgeFinset.card = 0 := by simp [G]
  have eh : H.edgeFinset.card = 1 := by decide
  have he0 := empty_edge_bound G rfl
  have zg := zero_if_few_edges G he0
  have zh := zero_if_few_edges H (by omega)
  refine ⟨G, H, hg, hh, (three_two G hg).mpr ⟨he0, zg⟩,
    (three_two H hh).mpr ⟨by omega, zh⟩, zg, zh, ?_⟩
  rintro ⟨e⟩
  have he := e.card_edgeFinset_eq
  omega

/-- For the unrestricted family at (n,r)=(3,3), the exact second score
is √6 and equality characterizes the path up to isomorphism. -/
theorem three_three (G : SimpleGraph (Fin 3)) (hne : ¬ Nonempty (G ≃g turanGraph 3 3)) :
    index G ≤ Real.sqrt 6 ∧ (index G = Real.sqrt 6 ↔ Nonempty (G ≃g turanGraph 3 2)) := by
  classical
  have hf : G.CliqueFree 3 := by
    apply triangleFree_if_not_top
    intro ht
    apply hne
    rw [ht, turanGraph_eq_top.mpr (Or.inr le_rfl)]
    exact ⟨Iso.refl⟩
  by_cases h : Nonempty (G ≃g turanGraph 3 2)
  · have hs := (index_iso G h.some).trans path_index
    exact ⟨hs.le, iff_of_true hs h⟩
  · have hz := ((three_two G hf).mp h).2
    have hp : (0 : ℝ) < Real.sqrt 6 := by positivity
    exact ⟨hz.trans_le hp.le, iff_of_false (ne_of_lt (hz.trans_lt hp)) h⟩

/-- The path witnesses the exact minimum loss at order three and clique limit three. -/
theorem three_three_attained :
    (turanGraph 3 2).CliqueFree 4 ∧ ¬ Nonempty (turanGraph 3 2 ≃g turanGraph 3 3) ∧
    index (turanGraph 3 3) - index (turanGraph 3 2) = 2 * Real.sqrt 3 - Real.sqrt 6 := by
  refine ⟨cliqueFree_of_card_lt (by simp), ?_, by rw [path_index, triangle_index]⟩
  rintro ⟨e⟩
  have he := e.card_edgeFinset_eq
  rw [path_edges, triangle_edges] at he
  omega

/-- A larger coefficient cannot be a lower bound for all nonwinners. -/
theorem larger_gap_fails (c : ℝ) (hc : (2 * Real.sqrt 3 - Real.sqrt 6) / 3 < c) :
    ∃ (n r : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n ∧ 2 ≤ r ∧ r ≤ n ∧ G.CliqueFree (r+1) ∧
      ¬ Nonempty (G ≃g turanGraph n r) ∧
      index (turanGraph n r) - index G < c * (n : ℝ) * ((n : ℝ) - 2) := by
  refine ⟨3, 3, turanGraph 3 2, by decide, by decide, le_rfl,
    three_three_attained.1, three_three_attained.2.1, ?_⟩
  rw [three_three_attained.2.2]
  push_cast
  linarith

end RunnerUp
