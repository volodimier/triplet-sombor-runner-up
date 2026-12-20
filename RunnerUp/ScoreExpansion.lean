module

public import RunnerUp.AllScore

/-!
# Aggregated expansion with signed error bounds
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph

/-- The first three power sums of the offsets determine the approximation
of the unrestricted score. The signed error is bounded on both sides. -/
def scoreExpansion {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H P₁ P₂ P₃ : ℝ) : Prop :=
  let V := ((n:ℝ)-2)*(n*P₂-P₁^2)
  let X := (n:ℝ)*((n:ℝ)-3)*P₃-P₁^3+3*P₁*P₂
  ∃ ρ : ℝ, allScore G / Real.sqrt 3 =
    N n*H/2 + ((n:ℝ)-1)*((n:ℝ)-2)*P₁/12 + V/(36*H) - X/(108*H^2) + ρ ∧
    -V/(36*(H-3)^3) ≤ ρ ∧ ρ ≤ 49*V/(324*(H-3)^3)

end RunnerUp
