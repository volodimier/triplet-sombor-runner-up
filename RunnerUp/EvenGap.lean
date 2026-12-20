module

public import RunnerUp.Midpoint
public import RunnerUp.Even
public import RunnerUp.Move
public import RunnerUp.Limit

/-!
# Sharp gap comparisons on the even bipartite family

For a balanced two-colouring of 2q vertices we move one vertex to the other
part. The lower deviation bound proves a strict inequality at each order.
The upper bound converts a finite numerical witness from `even_upper_exists`
into a comparison of the two graph indices.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO TripletTuran

private theorem even_data {q : ℕ} (hq : 2 ≤ q)
    (c : Fin (2*q) → Fin 2) (x : Fin (2*q)) (hx : c x = 0)
    (h0 : part c 0 = q) (h1 : part c 1 = q) :
    let T := multi c
    let B := multi (recolor c x 1)
    Q T - Q B = Sharp.M (2 * (q : ℝ)) q q ∧
    m T - m B = (q : ℝ) - 1 ∧
    dev T q = 0 ∧
    ((q : ℝ)^2 - 1) * (q - 1) * (2 * (q : ℝ) - 3)^2 /
      (3 * (2 * (q : ℝ) + 1)^2) ≤ dev B q ∧
    dev B q ≤ ((q : ℝ)^2 - 1) * (q - 1) * (2 * (q : ℝ) + 3)^2 /
      (3 * (2 * (q : ℝ) - 1)^2) := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [move_Q c x 0 1 hx hne, h0, h1]
    push_cast
    rfl
  · rw [move_m c x 0 1 hx hne, h0, h1]
    ring
  · apply dev_regular _ _ (by positivity)
    intro v
    have hc : part c (c v) = q := by
      rcases (show c v = 0 ∨ c v = 1 by omega) with hv | hv
      · rwa [hv]
      · rwa [hv]
    rw [multi_degree, Fintype.card_fin, hc, show 2 * q - q = q by omega]
  · obtain ⟨ha, hb, _⟩ := recolor_parts c x 0 1 hx hne
    rw [h0] at ha
    rw [h1] at hb
    have h := even_variance (recolor c x 1) hq ha hb
    rw [even_count (recolor c x 1) hq ha hb] at h
    exact h

/-- Each finite even member has a gap strictly above the limiting coefficient. -/
theorem even_gap {q : ℕ} (hq : 2 ≤ q) (c : Fin (2*q) → Fin 2)
    (x : Fin (2*q)) (hx : c x = 0) (h0 : part c 0 = q) (h1 : part c 1 = q) :
    2 * Real.sqrt 3 / 9 * (↑(2*q : ℕ) : ℝ) * ((↑(2*q : ℕ) : ℝ) - 2) <
      index (multi c) - index (multi (recolor c x 1)) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨hQ, hm, ht, hlo, _⟩ := even_data hq c x hx h0 h1
  apply gap_of_margin _ _ (q : ℝ) (by linarith only [hq'])
  rw [hQ, hm, ht]
  push_cast
  linarith only [Sharp.bipartite_even q hq', hlo]

/-- At the order given by the upper estimate, the actual loss is smaller
than the proposed coefficient times n(n−2). -/
theorem even_below {q : ℕ} (hq : 2 ≤ q) (c : Fin (2*q) → Fin 2)
    (x : Fin (2*q)) (hx : c x = 0) (h0 : part c 0 = q) (h1 : part c 1 = q)
    (C : ℝ) (hC :
      Sharp.M (2 * (q : ℝ)) q q + 3 * (q : ℝ)^2 * (q - 1) +
        ((q : ℝ)^2 - 1) * (q - 1) * (2 * (q : ℝ) + 3)^2 /
          (3 * (2 * (q : ℝ) - 1)^2) <
      2 * (Real.sqrt 3 * q) * (C * (2 * (q : ℝ)) * (2 * (q : ℝ) - 2))) :
    index (multi c) - index (multi (recolor c x 1)) <
      C * (2 * (q : ℝ)) * (2 * (q : ℝ) - 2) := by
  obtain ⟨hQ, hm, ht, _, hhi⟩ := even_data hq c x hx h0 h1
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * (Real.sqrt 3 * q) by positivity)
  rw [mul_sub _ (index _), midpoint_identity, midpoint_identity, ht]
  linarith only [hQ, congrArg (fun z => 3 * (q : ℝ)^2 * z) hm, hhi, hC]

end RunnerUp
