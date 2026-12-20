module

public import RunnerUp.EdgeDegrees
public import RunnerUp.Omitted
public import RunnerUp.OmittedCycle
public import RunnerUp.Spread

/-!
# Excluding the exceptional configuration

When parts have size two or three and at least four more triples are
disconnected than in the balanced graph, their weight cost outweighs
the possible change in the unrestricted sum.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset TripletTuran

variable {n r : ℕ}

private theorem cycle_margin (n p : ℝ) (hn : 4 ≤ n) (hp : p = 2 ∨ p = 3) :
    n*(n-2)/18*(n*((n-1)-(n-3))/((n-3)*(n-1)) + 0/(n-1)) <
    4*(n-3) - (p-1)*(n-2*p+1) := by
  have h₁ : 0 < n-1 := by linarith
  have h₃ : 0 < n-3 := by linarith
  field_simp
  apply sub_pos.mp
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hn
  rcases hp with rfl | rfl <;> ring_nf <;> positivity

private theorem cycle_pair (hr : 3 ≤ r) (c : Fin n → Fin r)
    (hs : ∀ i, part c i = 2 ∨ part c i = 3) :
    ∃ (x : Fin n) (i j : Fin r), c x = i ∧ i ≠ j ∧ part c i = part c j := by
  let a : Fin r := ⟨0, by omega⟩
  let b : Fin r := ⟨1, by omega⟩
  let d : Fin r := ⟨2, by omega⟩
  have hp : ∃ i j, i ≠ j ∧ part c i = part c j := by
    by_cases hab : part c a = part c b
    · exact ⟨a,b,by simp [a,b],hab⟩
    by_cases had : part c a = part c d
    · exact ⟨a,d,by simp [a,d],had⟩
    refine ⟨b,d,by simp [b,d],?_⟩
    have := hs a
    have := hs b
    have := hs d
    omega
  obtain ⟨i,j,hij,he⟩ := hp
  have hi : 0 < part c i := by have := hs i; omega
  obtain ⟨x,hx⟩ := card_pos.mp hi
  exact ⟨x,i,j,(mem_filter.mp hx).2,hij,he⟩

/-- A graph with the degree and triple-count losses of the exceptional
five-cycle is beaten by a move between two equally sized parts. -/
theorem cycle_strict (hn : 4 ≤ n) (hr : 3 ≤ r) (_hrn : r ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (_hb : Balanced (part c))
    (hdom : ∀ v, G.degree v ≤ (multi c).degree v)
    (he : G.edgeFinset.card+1 = (multi c).edgeFinset.card)
    (hs : ∀ i, part c i = 2 ∨ part c i = 3)
    (hd : ∀ v, n-3 ≤ G.degree v)
    (hm : m G + 4 ≤ m (multi c)) :
    ∃ (x : Fin n) (i j : Fin r), c x = i ∧ i ≠ j ∧ part c i = part c j ∧
      index G < index (multi (recolor c x j)) := by
  have hom := omitted_cycle hn G c hs hd hm
  obtain ⟨x,i,j,hx,hij,hp⟩ := cycle_pair hr c hs
  refine ⟨x,i,j,hx,hij,hp,?_⟩
  let C := multi (recolor c x j)
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp' : (part c i:ℝ) = 2 ∨ (part c i:ℝ) = 3 := by exact_mod_cast hs i
  have hdeg (v : Fin n) : (n:ℝ)-3 ≤ (G.degree v:ℝ) ∧ (G.degree v:ℝ) ≤ (n:ℝ)-3+2 := by
    have h₁ : (n:ℝ)-3 ≤ (G.degree v:ℝ) := by
      rw [← Nat.cast_ofNat (R := ℝ) (n := 3), ← Nat.cast_sub (show 3 ≤ n by omega)]
      exact_mod_cast hd v
    have h₂ : (G.degree v:ℝ)+1 ≤ n := by
      exact_mod_cast (show G.degree v + 1 ≤ n by simpa using G.degree_lt_card_verts v)
    exact ⟨h₁,by linarith⟩
  have hC (v : Fin n) : (C.degree v:ℝ) ≤ (n:ℝ)-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show C.degree v + 1 ≤ n by simpa using C.degree_lt_card_verts v)
  have heq : G.edgeFinset.card = C.edgeFinset.card := by
    have hm := move_edges c x i j hx hij
    rw [← hp, sub_self, zero_add, ← he, Nat.cast_add, Nat.cast_one] at hm
    exact_mod_cast (show (G.edgeFinset.card:ℝ) = C.edgeFinset.card by unfold C; linarith)
  have hk : (∑ v, (G.degree v:ℝ)^2) ≤ (∑ v, (C.degree v:ℝ)^2) + 0 := by
    have h := degree_square_bound G c x i j hx hij rfl hp.symm he hdom (n-3) (fun v _ => hd v)
    rw [Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_ofNat] at h
    unfold C
    rcases hp' with h' | h' <;> linarith only [h,h']
  have hu := spread_bound (by omega) G C heq ((n:ℝ)-3) ((n:ℝ)-1) 0 (by linarith)
    (by linarith) hdeg hC hk
  have hm := omitted_move c x i j hx hij rfl hp.symm
  have hlt := hu.trans_lt (cycle_margin n (part c i) hn' hp')
  apply (div_lt_div_iff_of_pos_right (by positivity : 0 < Real.sqrt 3)).mp
  unfold C at hlt
  simp only [sub_div] at hlt hom hm
  linarith only [hlt,hom,hm]

end RunnerUp
