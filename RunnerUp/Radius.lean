module

public import Turan.Model

@[expose] public section

/-!
# Degree intervals for the equal-pair transfer

In a balanced partition containing two parts of size `p`, choose a center
within half a unit of `n - p` and every degree. This prepares the midpoint
estimate for the quantitative gap.
-/

namespace RunnerUp
open TSO Finset

/-- All parts are nonempty if there are at least as many vertices as colors.
An empty part would force every other part to contain at most one vertex. -/
private theorem nonempty_parts {n r : ℕ} (c : Fin n → Fin r)
    (hrn : r ≤ n) (hb : Balanced (part c)) (k : Fin r) : 1 ≤ part c k := by
  by_contra! h
  have hh : ∑ l, part c l < ∑ _l : Fin r, 1 := by
    exact sum_lt_sum (fun l _ => by have := hb l k; omega) ⟨k, mem_univ _, h⟩
  rw [sum_part, Fintype.card_fin] at hh
  simp at hh
  omega

/-- If the repeated size is minimal, center the degree interval at
`n - p - 1/2`. Otherwise the repeated size is maximal and the appropriate
center is `n - p + 1/2`. The singleton case always uses the lower center. -/
theorem center {n r p : ℕ} (c : Fin n → Fin r) (i j : Fin r) (hij : i ≠ j)
    (hn : 4 ≤ n) (hr : 3 ≤ r) (hrn : r ≤ n)
    (hb : Balanced (part c)) (hi : part c i = p) (hj : part c j = p) :
    1 ≤ p ∧ 3*p ≤ n+1 ∧ ∃ d : ℝ, 1/2 ≤ d ∧
      (n:ℝ) - p - 1/2 ≤ d ∧ d ≤ (n:ℝ) - p + 1/2 ∧
      (p = 1 → d = (n:ℝ)-p-1/2) ∧
      ∀ v, d-1/2 ≤ ((multi c).degree v : ℝ) ∧ ((multi c).degree v : ℝ) ≤ d+1/2 := by
  have pos := nonempty_parts c hrn hb
  have hp : 1 ≤ p := hi ▸ pos i
  have hsize : 3*p ≤ n+1 := by
    obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card
      (show #({i,j} : Finset (Fin r)) < #(@univ (Fin r) _) by
        rw [card_pair hij, card_univ, Fintype.card_fin]; omega)
    have h := sum_le_sum_of_subset (f := part c) (subset_univ (insert k {i,j}))
    rw [sum_insert hk, sum_pair hij, sum_part, Fintype.card_fin, hi, hj] at h
    have := hb i k
    omega
  have hpn : (p : ℝ) + 2 ≤ n := by
    exact_mod_cast (show p+2 ≤ n by omega)
  have degree (v : Fin n) : ((multi c).degree v : ℝ) = n - (part c (c v) : ℝ) := by
    have hle : part c (c v) ≤ n := by have := hb (c v) i; omega
    rw [multi_degree, Fintype.card_fin, Nat.cast_sub hle]
  refine ⟨hp, hsize, ?_⟩
  by_cases hmin : ∀ k, p ≤ part c k
  · refine ⟨(n:ℝ) - p - 1/2, by linarith, le_rfl, by linarith, fun _ => rfl, ?_⟩
    intro v
    have hl : (p:ℝ) ≤ part c (c v) := by exact_mod_cast hmin (c v)
    have hu : (part c (c v) : ℝ) ≤ p + 1 := by exact_mod_cast (hi ▸ hb (c v) i : part c (c v) ≤ p + 1)
    rw [degree v]
    constructor <;> linarith
  · push Not at hmin
    obtain ⟨k, hk⟩ := hmin
    have := pos k
    refine ⟨(n:ℝ) - p + 1/2, by linarith, by linarith, le_rfl, ?_, ?_⟩
    · intro h
      omega
    intro v
    have hl : (p:ℝ) ≤ part c (c v) + 1 := by
      exact_mod_cast (hi ▸ hb i (c v) : p ≤ part c (c v) + 1)
    have hu : (part c (c v) : ℝ) ≤ p := by
      exact_mod_cast (show part c (c v) ≤ p by have := hb (c v) k; omega)
    rw [degree v]
    constructor <;> linarith

end RunnerUp
