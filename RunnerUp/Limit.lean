module

public import Turan.Basic
public import Sharp

/-!
# Sharpness estimate for the even bipartite family

For parts of sizes `q - 1, q + 1`, the upper bound on the loss from the
midpoint formula has an explicit error term. The polynomial estimate below
allows us to choose a finite witness against any proposed larger coefficient.
-/

@[expose] public section
noncomputable section
namespace RunnerUp

/-- After division by `2 √3 q · (2q) · (2q-2)`, the right hand side is
`2 √3 / 9 + 6 / (8 √3 q)`. -/
theorem even_upper_estimate (q : ℝ) (hq : 2 ≤ q) :
    Sharp.M (2 * q) q q + 3 * q^2 * (q - 1) +
      (q^2 - 1) * (q - 1) * (2 * q + 3)^2 / (3 * (2 * q - 1)^2) <
      (16 / 3 * q + 6) * (q * (q - 1)) := by
  let u := q - 2
  have hu : 0 ≤ u := sub_nonneg.mpr hq
  have hd : 0 < 3 * (2 * q - 1)^2 := by
    have : 0 < 2 * q - 1 := by linarith
    positivity
  apply (mul_lt_mul_iff_right₀ hd).mp
  rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hd)]
  apply sub_pos.mp
  calc
    0 < 32 * u^4 + 136 * u^3 + 196 * u^2 + 116 * u + 24 := by positivity
    _ = _ := by dsimp [Sharp.M, Sharp.P, u]; ring

/-- Every larger coefficient is defeated at some finite even order. -/
theorem even_upper_exists (C : ℝ) (hC : 2 * Real.sqrt 3 / 9 < C) :
    ∃ q : ℕ, 2 ≤ q ∧
      Sharp.M (2 * (q : ℝ)) q q + 3 * (q : ℝ)^2 * (q - 1) +
        ((q : ℝ)^2 - 1) * (q - 1) * (2 * (q : ℝ) + 3)^2 /
          (3 * (2 * (q : ℝ) - 1)^2) <
      2 * (Real.sqrt 3 * q) * (C * (2 * (q : ℝ)) * (2 * (q : ℝ) - 2)) := by
  have hroot : 0 < Real.sqrt 3 := by positivity
  have hd : 0 < 8 * Real.sqrt 3 * C - 16 / 3 := by
    have hm := mul_lt_mul_of_pos_left hC hroot
    nlinarith only [hm, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  obtain ⟨q, hq⟩ := exists_nat_gt (max 2 (6 / (8 * Real.sqrt 3 * C - 16 / 3)))
  obtain ⟨hq2, hqC⟩ := max_lt_iff.mp hq
  have hqn : 2 ≤ q := by exact_mod_cast hq2.le
  have hb : (16 : ℝ) / 3 * q + 6 < 8 * Real.sqrt 3 * C * q := by
    linarith only [(div_lt_iff₀ hd).mp hqC]
  have hpos : 0 < (q : ℝ) * (q - 1) :=
    mul_pos (by linarith only [hq2]) (by linarith only [hq2])
  refine ⟨q, hqn, (even_upper_estimate q hq2.le).trans ?_⟩
  calc
    _ < 8 * Real.sqrt 3 * C * q * ((q : ℝ) * (q - 1)) :=
      mul_lt_mul_of_pos_right hb hpos
    _ = _ := by ring

end RunnerUp
