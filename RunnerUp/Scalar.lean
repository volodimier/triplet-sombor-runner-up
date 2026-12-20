module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum.RealSqrt

/-!
# A single triple in the comparison between two moves

For three full-graph degrees d, use offsets 2d − H. In either competitor
these offsets have at most three possible values. The expansion below
is exact and bounds its signed remainder in terms of the variance.
-/

@[expose] public section
noncomputable section
namespace RunnerUp.Scalar

/-- Average of the three offsets. -/
def mean (a b c : ℝ) : ℝ := (a+b+c)/3

/-- Population variance with divisor three. -/
def variance (a b c : ℝ) : ℝ := (a^2+b^2+c^2)/3 - (mean a b c)^2

/-- Allowed offsets when we split two smaller parts. -/
def small (h : ℝ) : Prop := h = -1 ∨ h = 1 ∨ h = 3

/-- Allowed offsets when we split two larger parts. -/
def large (h : ℝ) : Prop := h = -3 ∨ h = -1 ∨ h = 1

/-- The three vertices come from the same one of the two competitors. -/
def allowed (a b c : ℝ) : Prop :=
  (small a ∧ small b ∧ small c) ∨ (large a ∧ large b ∧ large c)

/-- The two within-triple identities used in the moment sums. -/
theorem moment_identities (a b c : ℝ) :
    9 * variance a b c = (a-b)^2 + (b-c)^2 + (c-a)^2 ∧
    27 * mean a b c * variance a b c = 2*(a^3+b^3+c^3) - 6*a*b*c := by
  unfold variance mean
  constructor <;> ring

set_option maxHeartbeats 3000000 in
/-- Elementary bounds for every ordered choice of the three offsets.
The larger values of the absolute mean can only occur at zero variance. -/
theorem input_bounds (a b c : ℝ) (h : allowed a b c) :
    -3 ≤ mean a b c ∧ 0 ≤ variance a b c ∧ variance a b c ≤ 4 ∧
    (variance a b c = 0 ∨ (mean a b c)^2 ≤ 49/9) := by
  rcases h with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ <;>
    rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    norm_num [variance, mean]

/-- Signed error left after the constant, variance and mixed-moment terms. -/
def remainder (H x v : ℝ) : ℝ :=
  let y := H+x
  v*x^2 / (4*H^2*y) - v^2 / (4*y*(Real.sqrt (y^2+v)+y)^2)

private theorem rationalize (y v : ℝ) (hy : 0 < y) (hv : 0 ≤ v) :
    Real.sqrt (y^2+v)/2 = y/2 + v/(4*y) - v^2/(4*y*(Real.sqrt (y^2+v)+y)^2) := by
  let z := Real.sqrt (y^2+v)
  have hz : 0 < z+y := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hy
  have he : v = (z-y)*(z+y) := by
    have hh : z^2 = y^2+v := Real.sq_sqrt (by positivity)
    linarith only [hh]
  change z/2 = y/2 + v/(4*y) - v^2/(4*y*(z+y)^2)
  rw [he]
  field_simp
  ring

/-- Exact expansion of the normalized square root by rationalization. -/
theorem expansion (H x v : ℝ) (hH : 9 ≤ H) (hx : -3 ≤ x) (hv : 0 ≤ v) :
    Real.sqrt ((H+x)^2+v)/2 =
      (H+x)/2 + v/(4*H) - x*v/(4*H^2) + remainder H x v := by
  have hy : 0 < H+x := by linarith
  have hH' : 0 < H := by linarith
  have he : v/(4*(H+x)) = v/(4*H) - x*v/(4*H^2) + v*x^2/(4*H^2*(H+x)) := by
    field_simp
    ring
  rw [rationalize _ _ hy hv, he]
  unfold remainder
  ring

/-- Asymmetric bounds on the signed remainder. -/
theorem remainder_bounds (H x v : ℝ) (hH : 9 ≤ H) (hx : -3 ≤ x)
    (hv : 0 ≤ v) (hv' : v ≤ 4) (hx' : v = 0 ∨ x^2 ≤ 49/9) :
    -v/(4*(H-3)^3) ≤ remainder H x v ∧
    remainder H x v ≤ 49*v/(36*(H-3)^3) := by
  let y := H+x
  let z := Real.sqrt (y^2+v)
  have hb : 0 < H-3 := by linarith
  have hH' : 0 < H := by linarith
  have hy : H-3 ≤ y := by unfold y; linarith
  have hy' : 0 < y := hb.trans_le hy
  have hz : y ≤ z := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_right hv
  have hz' : 0 < z := hy'.trans_le hz
  have h₁ : v*x^2/(4*H^2*y) ≤ 49*v/(36*(H-3)^3) := by
    have hnum : v*x^2 ≤ v*(49/9) := by
      rcases hx' with rfl | hx''
      · simp
      · exact mul_le_mul_of_nonneg_left hx'' hv
    have hden : 4*(H-3)^3 ≤ 4*H^2*y := by
      rw [show 4*(H-3)^3 = 4*(H-3)^2*(H-3) by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hb.le (by linarith : H-3 ≤ H) 2) (by norm_num)) hy hb.le (by positivity)
    calc
      _ ≤ v*(49/9)/(4*(H-3)^3) := div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = _ := by field_simp; ring
  have h₂ : v^2/(4*y*(z+y)^2) ≤ v/(4*(H-3)^3) := by
    have hnum : v^2 ≤ 4*v := by rw [sq]; exact mul_le_mul_of_nonneg_right hv' hv
    have hden : 16*(H-3)^3 ≤ 4*y*(z+y)^2 := by
      rw [show 16*(H-3)^3 = 4*(H-3)*(2*(H-3))^2 by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hy (by norm_num))
        (pow_le_pow_left₀ (by positivity) (by linarith only [hy,hz]) 2)
        (sq_nonneg _) (by positivity)
    calc
      _ ≤ 4*v/(16*(H-3)^3) := div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = _ := by field_simp; ring
  have hp : 0 ≤ v*x^2/(4*H^2*y) := by positivity
  have hq : 0 ≤ v^2/(4*y*(z+y)^2) := by positivity
  change -v/(4*(H-3)^3) ≤ v*x^2/(4*H^2*y) - v^2/(4*y*(z+y)^2) ∧
    v*x^2/(4*H^2*y) - v^2/(4*y*(z+y)^2) ≤ 49*v/(36*(H-3)^3)
  rw [neg_div]
  exact ⟨by linarith only [hp,h₂], by linarith only [hq,h₁]⟩

/-- Apply the exact formula and both error bounds to three actual degrees. -/
theorem weight_expansion (H d₁ d₂ d₃ : ℝ) (hH : 9 ≤ H)
    (h : allowed (2*d₁-H) (2*d₂-H) (2*d₃-H)) :
    let x := mean (2*d₁-H) (2*d₂-H) (2*d₃-H)
    let v := variance (2*d₁-H) (2*d₂-H) (2*d₃-H)
    Real.sqrt (d₁^2+d₂^2+d₃^2) / Real.sqrt 3 =
      (H+x)/2 + v/(4*H) - x*v/(4*H^2) + remainder H x v ∧
    -v/(4*(H-3)^3) ≤ remainder H x v ∧
    remainder H x v ≤ 49*v/(36*(H-3)^3) := by
  intro x v
  obtain ⟨hx,hv,hv',hx'⟩ := input_bounds _ _ _ h
  refine ⟨?_, remainder_bounds H x v hH hx hv hv' hx'⟩
  rw [← expansion H x v hH hx hv, ← Real.sqrt_div (by positivity),
    show (d₁^2+d₂^2+d₃^2)/3 = ((H+x)^2+v)/4 by dsimp [x,v,variance,mean]; ring,
    Real.sqrt_div (add_nonneg (sq_nonneg _) hv)]
  norm_num [v]

end RunnerUp.Scalar
