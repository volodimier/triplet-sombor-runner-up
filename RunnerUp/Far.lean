module

public import RunnerUp.LastPair
public import RunnerUp.Variance
public import RunnerUp.Strict

/-!
# Unbalanced comparison graphs with three or more colors

A complete transfer or the loss of two degree units pays for the deviation
of the final candidate. Only equality with that candidate can survive.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset TripletTuran

variable {n r : ℕ}

theorem far_pair (hn : 4 ≤ n) (hr : 3 ≤ r) (hrn : r ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (hu : ¬ Balanced (part c)) (hd : ∀ v, G.degree v ≤ (multi c).degree v)
    (hrig : (∀ v, G.degree v = (multi c).degree v) → G = multi c) :
    ∃ (b : Fin n → Fin r) (x : Fin n) (i j : Fin r), Balanced (part b) ∧ b x = i ∧
      i ≠ j ∧ part b i = part b j ∧
      (G = multi (recolor b x j) ∨ index G < index (multi (recolor b x j))) := by
  obtain ⟨b,x,i,j,hb,hx,hij,hp,hm,hq⟩ := last_pair hn hr hrn c hu
  refine ⟨b,x,i,j,hb,hx,hij,hp,?_⟩
  let C := recolor b x j
  by_cases h : G = multi C
  · exact Or.inl h
  right
  obtain ⟨hs,hdeg⟩ := pair_degrees hr hrn b x i j hb hx hij hp
  obtain ⟨d,hpos,hdev⟩ := variance_bound (D := n-part b i) hn (by omega) (multi C) hdeg
  obtain ⟨hm₀,hq₀⟩ := dominated_moments G c hd
  refine strict_compare G (multi C) d hpos (hm₀.trans hm) (hdev.trans_le ?_)
  rcases hq with rfl | hq
  · have hmin (v : Fin n) : Fintype.card (Fin n) - 1 ≤ 2*(multi C).degree v := by
      have hh : n - part b i - 1 ≤ (multi C).degree v := (hdeg v).1
      rw [Fintype.card_fin]
      omega
    have hc := cap_deficit G (multi C) (by rw [Fintype.card_fin]; omega)
      hd hmin (rigid_edges G C hd hrig h)
    rw [Fintype.card_fin, ← (counts_multi C).2] at hc
    linarith only [hc,(counts_le G).2]
  · unfold C
    linarith only [hq,hq₀]

end RunnerUp
