module

public import Turan.Counts
public import Turan.Model

/-!
# Counting paths in triangle-free graphs

Every connected induced triple can be produced by adjoining the centre
to a pair of its neighbours. In a triangle-free graph each edge has
disjoint endpoint neighbourhoods. These facts bound the path count by
a function of the number of edges.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset

variable {n : ℕ}

lemma bip_choose_two (d : ℕ) :
    (d.choose 2 : ℝ) = (d : ℝ) * (d - 1) / 2 := by
  cases d with
  | zero => simp
  | succ d =>
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
    have h : (d+1).choose 2 * 2 = (d+1) * d := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self (d+1)).two_dvd]
      simp
    simpa using congrArg (Nat.cast : ℕ → ℝ) h

/-- Count a triple at each vertex adjacent to both others. -/
theorem m_le_paths (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    m G ≤ ∑ v, (G.degree v : ℝ) * (G.degree v - 1) / 2 := by
  let paths (v : Fin n) := ((G.neighborFinset v).powersetCard 2).image (insert v)
  have hc : connectedTriples G ⊆ univ.biUnion paths := by
    intro s hs
    obtain ⟨h, v, x, y, hx, hy, rfl⟩ := (mem_connectedTriples G).mp hs
    have hxy : x ≠ y := by
      rintro rfl
      simp [card_pair hx.ne] at h
    refine mem_biUnion.mpr ⟨v, mem_univ _, mem_image.mpr ⟨{x,y}, ?_, rfl⟩⟩
    refine mem_powersetCard.mpr ⟨?_, card_pair hxy⟩
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact (mem_neighborFinset _ _ _).mpr hx
    · exact (mem_neighborFinset _ _ _).mpr hy
  calc
    m G ≤ ((∑ v, (paths v).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hc).trans card_biUnion_le)
    _ ≤ _ := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro v _
      rw [← bip_choose_two, Nat.cast_le, ← card_neighborFinset_eq_degree, ← card_powersetCard]
      exact card_image_le

private lemma adj_sum_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (v w : Fin n) (h : G.Adj v w) : G.degree v + G.degree w ≤ n := by
  have hd : Disjoint (G.neighborFinset v) (G.neighborFinset w) := by
    apply Finset.disjoint_left.mpr
    intro x hv hw
    exact G.isIndepSet_neighborSet_of_triangleFree hG x
      ((mem_neighborFinset _ _ _).mp hv).symm ((mem_neighborFinset _ _ _).mp hw).symm h.ne h
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_union_of_disjoint hd]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

private lemma sum_neighbors (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑ v, ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ)) = ∑ v, (G.degree v : ℝ)^2 := by
  simp_rw [neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  simp_rw [show ∀ w, G.Adj w v ↔ G.Adj v w from fun w => ⟨Adj.symm, Adj.symm⟩]
  rw [← sum_filter, ← neighborFinset_eq_filter, sum_const, nsmul_eq_mul,
    card_neighborFinset_eq_degree, sq]

/-- Every length-two path contributes a pair of adjacent edges. The
disjointness of endpoint neighbourhoods bounds their total number. -/
theorem bip_m_le_edges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    m G ≤ ((n : ℝ)-2)*G.edgeFinset.card/2 := by
  have h : (∑ v, (G.degree v : ℝ)^2) ≤ ∑ v, (G.degree v : ℝ) * (n - G.degree v : ℝ) := by
    rw [← sum_neighbors]
    refine sum_le_sum fun v _ => ?_
    calc
      _ ≤ ∑ _w ∈ G.neighborFinset v, ((n : ℝ) - G.degree v) := by
        apply sum_le_sum
        intro w hw
        have h' : (G.degree v : ℝ) + G.degree w ≤ n := by
          exact_mod_cast adj_sum_bound G hG v w ((mem_neighborFinset _ _ _).mp hw)
        linarith
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
  have hs : (∑ v, (G.degree v : ℝ)) = 2 * G.edgeFinset.card := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have h' : (∑ v, (G.degree v : ℝ)^2) ≤ n * (G.edgeFinset.card : ℝ) := by
    simp_rw [mul_sub, ← sq, sum_sub_distrib, ← sum_mul, hs] at h
    linarith
  apply (m_le_paths G).trans
  simp_rw [mul_sub, mul_one, ← sq, div_eq_mul_inv, ← sum_mul, sum_sub_distrib, hs]
  linarith

end RunnerUp
