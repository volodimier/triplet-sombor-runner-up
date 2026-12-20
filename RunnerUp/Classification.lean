module

public import RunnerUp.Bipartite
public import RunnerUp.Candidate
public import RunnerUp.Cycle
public import RunnerUp.Edge
public import RunnerUp.Far
public import RunnerUp.Rigid
public import RunnerUp.Selected
public import RunnerUp.TwoMissing

/-!
# Exact classification of second place

For r ≥ 3 every competitor either is a transfer between equal classes of
a balanced coloring or is beaten strictly by one. The signed comparison
then selects the unique maximizing shape. For r = 2 see Bipartite, and for
the two cases of order three see Three.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open SimpleGraph TSO TripletTuran

variable {n r : ℕ}

/-- The degree comparison splits into an unbalanced partition, a deficit
of at least two edges and a deficit of one. In the last case the comparison
is either an edge deletion or has the exceptional five-cycle losses. -/
theorem reduces_to_pair (hn : 4 ≤ n) (hr : 3 ≤ r) (hrn : r ≤ n)
    (G : SimpleGraph (Fin n)) (hf : G.CliqueFree (r+1))
    (hne : ¬ Nonempty (G ≃g turanGraph n r)) :
    ∃ (b : Fin n → Fin r) (x : Fin n) (i j : Fin r), Balanced (part b) ∧ b x=i ∧
      i≠j ∧ part b i=part b j ∧
      (G = multi (recolor b x j) ∨ index G < index (multi (recolor b x j))) := by
  classical
  obtain ⟨c,hd,hrig,_,hnear⟩ := dominate_near G (by omega : 0 < r) hf
  by_cases hb : Balanced (part c)
  · have hg : G ≠ multi c := by
      obtain ⟨v,hv⟩ := exists_loss (by omega : 0 < r) G hf hne c hb hd
      exact fun he => hv.not_ge (degree_le_of_le he.ge)
    have hlt := rigid_edges G c hd hrig hg
    by_cases he : G.edgeFinset.card+1 = (multi c).edgeFinset.card
    · rcases hnear hb he with hsub | ⟨hs,_,_,hdeg,hm⟩
      · obtain ⟨x,i,j,hx,hij,hp,h⟩ := edge_alternative hn hr hrn G c hb hsub he
        exact ⟨c,x,i,j,hb,hx,hij,hp,h⟩
      · obtain ⟨x,i,j,hx,hij,hp,h⟩ := cycle_strict hn hr hrn G c hb hd he hs hdeg hm
        exact ⟨c,x,i,j,hb,hx,hij,hp,Or.inr h⟩
    · obtain ⟨x,i,j,hx,hij,hp,h⟩ := two_missing hn hr hrn G hf c hb hd (by omega)
      exact ⟨c,x,i,j,hb,hx,hij,hp,Or.inr h⟩
  · exact far_pair hn hr hrn G c hb hd hrig

/-- Any balanced coloring and any pair of the selected size give the
same second score. Equality is precisely isomorphism to this graph. -/
theorem multipartite_bound (hn : 4 ≤ n) (hr : 3 ≤ r) (hrn : r ≤ n)
    (c : Fin n → Fin r) (y : Fin n) (k l : Fin r) (hc : Balanced (part c))
    (hy : c y=k) (hkl : k≠l) (hk : part c k=selected n r) (hl : part c l=selected n r)
    (G : SimpleGraph (Fin n)) (hf : G.CliqueFree (r+1))
    (hne : ¬ Nonempty (G ≃g turanGraph n r)) :
    let C := multi (recolor c y l)
    index G ≤ index C ∧ (index G = index C ↔ Nonempty (G ≃g C)) := by
  obtain ⟨b,x,i,j,hb,hx,hij,hp,h⟩ := reduces_to_pair hn hr hrn G hf hne
  have hs := selected_best hr hrn b c x y i j k l hb hc hx hy hij hkl hp hk hl
  apply characterize
  rcases h with rfl | hlt
  · exact hs
  · exact Or.inr (hlt.trans_le (characterize _ _ hs).1)

/-- For every admissible order and clique limit from three colors and
four vertices, a single move of the prescribed size realizes second place.
It loses one edge and is unique up to isomorphism among all competitors. -/
theorem multipartite_runner_up (hn : 4 ≤ n) (hr : 3 ≤ r) (hrn : r ≤ n) :
    ∃ (b : Fin n → Fin r) (x : Fin n) (i j : Fin r),
      Balanced (part b) ∧ b x = i ∧ i ≠ j ∧
      part b i = selected n r ∧ part b j = selected n r ∧
      (multi (recolor b x j)).CliqueFree (r+1) ∧
      ¬ Nonempty (multi (recolor b x j) ≃g turanGraph n r) ∧
      (multi (recolor b x j)).edgeFinset.card + 1 = (turanGraph n r).edgeFinset.card ∧
      ∀ G : SimpleGraph (Fin n), G.CliqueFree (r+1) → ¬ Nonempty (G ≃g turanGraph n r) →
        index G ≤ index (multi (recolor b x j)) ∧
        (index G = index (multi (recolor b x j)) ↔ Nonempty (G ≃g multi (recolor b x j))) := by
  let b := colors n r (by omega)
  have hb : Balanced (part b) := colors_balanced n r _
  obtain ⟨x,i,j,hx,hij,hi,hj,hf,hne,he⟩ := selected_competes hr hrn
  exact ⟨b,x,i,j,hb,hx,hij,hi,hj,hf,hne,he,
    multipartite_bound hn hr hrn b x i j hb hx hij hi hj⟩

end RunnerUp
