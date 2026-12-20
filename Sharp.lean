module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Arithmetic estimates for the sharp triplet gap

These are the polynomial inequalities used after midpoint comparison.
They are independent of the graph reduction. All variables are real so
that subtracting from a part size or a degree never truncates.
-/

@[expose] public section
noncomputable section
namespace RunnerUp.Sharp

/-- Number of unordered triples, written as a polynomial. -/
def N (n : ℝ) : ℝ := n * (n - 1) * (n - 2) / 6

/-- Contribution of a part of size `a` to the sum of squared triple weights. -/
def P (n a : ℝ) : ℝ := a * (n - a)^3 * (n + a - 3) / 2

/-- Squared-weight loss on replacing parts `a, b` by `a - 1, b + 1`. -/
def M (n a b : ℝ) : ℝ :=
  P n a + P n b - P n (a - 1) - P n (b + 1)

/-- The repeated size is at least two and the other parts contain at least
`p - 1` vertices. The parameter shifts are `u = p - 2` and `v = n - 3p + 1`. -/
theorem repeated (n p : ℝ) (hp : 2 ≤ p) (hn : 3 * p - 1 ≤ n) :
    let D := n - p
    0 < M n p p + 3 * (D - 1 / 2)^2 * (p - 1) - (3 / 4) * N n -
      (4 / 3) * (D + 1 / 2) * n * (n - 2) := by
  let u := p - 2
  let v := n - (3 * p - 1)
  have hu : 0 ≤ u := sub_nonneg.mpr hp
  have hv : 0 ≤ v := sub_nonneg.mpr hn
  calc
    0 < (303 * u^3 + 543 * u^2 * v + 732 * u^2 + 221 * u * v^2 +
        1000 * u * v + 459 * u + 13 * v^3 + 172 * v^2 + 379 * v + 30) / 24 := by
      positivity
    _ = _ := by dsimp [N, M, P, u, v]; ring

/-- Two singleton parts with the lower midpoint. -/
theorem singleton (n : ℝ) (hn : 4 ≤ n) :
    let D := n - 1
    0 < M n 1 1 - (3 / 4) * N n - (4 / 3) * (D - 1 / 2) * n * (n - 2) := by
  let v := n - 4
  have hv : 0 ≤ v := sub_nonneg.mpr hn
  calc
    0 < (13 * v^3 + 61 * v^2 + 74 * v + 8) / 24 := by positivity
    _ = _ := by dsimp [N, M, P, v]; ring

/-- Odd bipartite order with parts `q, q + 1`. -/
theorem bipartite_odd (q : ℝ) (hq : 2 ≤ q) :
    let n := 2 * q + 1
    let d := q + 1 / 2
    0 < M n q (q + 1) + 3 * d^2 * (n - 2) - (3 / 4) * N n -
      (4 / 3) * d * n * (n - 2) := by
  let u := q - 2
  have hu : 0 ≤ u := sub_nonneg.mpr hq
  calc
    0 < (44 * u^3 + 340 * u^2 + 929 * u + 705) / 12 := by positivity
    _ = _ := by dsimp [N, M, P, u]; ring

/-- Even bipartite order after multiplying by the positive denominator
of the squared deviation term. -/
theorem bipartite_even_scaled (q : ℝ) (hq : 2 ≤ q) :
    let n := 2 * q
    0 < 3 * (2 * q + 1)^2 *
        (M n q q + 3 * q^2 * (q - 1) - (4 / 3) * q * n * (n - 2)) +
      (q^2 - 1) * (q - 1) * (2 * q - 3)^2 := by
  let u := q - 2
  have hu : 0 ≤ u := sub_nonneg.mpr hq
  calc
    0 < 8 * u^4 + 120 * u^3 + 518 * u^2 + 834 * u + 428 := by positivity
    _ = _ := by dsimp [M, P, u]; ring

/-- Even bipartite order in the original normalization. -/
theorem bipartite_even (q : ℝ) (hq : 2 ≤ q) :
    let n := 2 * q
    0 < M n q q + 3 * q^2 * (q - 1) - (4 / 3) * q * n * (n - 2) +
      (q^2 - 1) * (q - 1) * (2 * q - 3)^2 / (3 * (2 * q + 1)^2) := by
  have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hd : 0 < 3 * (2 * q + 1)^2 := by positivity
  apply (mul_pos_iff_of_pos_left hd).mp
  rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hd)]
  exact bipartite_even_scaled q hq

end RunnerUp.Sharp
