module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases

/-!
# Integer sign certificate for the two possible transfers

This file covers only the polynomial comparison after the moment expansion.
On writing n = r*q+t, the two transfers coexist when 2 ≤ t ≤ r−2.
The normalized score difference (small transfer minus large transfer) is
scaled by 324 H² (H−3)³. The central approximation in those units is A.
V is nine times the sum of within-triple variances, parametrized by the
number of vertices with |h| = 3. smallMargin and largeMargin subtract the
respective one-sided remainder bounds. The graph reduction, expansion and
remainder inequalities are separate arguments.
-/

@[expose] public section
namespace RunnerUp.Choice

def H (n q : ℤ) : ℤ := 2*n - 2*q - 1
def P (n q t : ℤ) : ℤ := n - 2*(q+1)*t - 4

def A (n q p : ℤ) : ℤ :=
  let h := H n q
  36*(h-3)^3 * (9*h^2*(n-4*q+1) - 6*h*n*(n-2) - 2*(n*(n-3)*(2*q+1)-3*p))

def V (n k p : ℤ) : ℤ := (n-2) * (n*(n+8*k)-p^2)

def smallMargin (n q t : ℤ) : ℤ :=
  let p := P n q t
  A n q p - (H n q)^2 * (49*V n (q+2) p + 9*V n (q-1) p)

def largeMargin (n q t : ℤ) : ℤ :=
  let p := P n q t
  (-(A n q p)) - (H n q)^2 * (49*V n (q-1) p + 9*V n (q+2) p)

/-- A sufficient lower bound for smallMargin when r ≥ 7. -/
def coarse (n q : ℤ) : ℤ :=
  A n q (-n-4) - (H n q)^2 * (49*V n (q+2) 0 + 9*V n (q-1) 0)

set_option maxHeartbeats 1500000

theorem coarse_positive (u x : ℤ) (hu : 0 ≤ u) (hx : 0 ≤ x) :
    0 < coarse (7*(u+1)+2+x) (u+1) := by
  simp only [coarse, A, H, V]
  ring_nf
  positivity

theorem small_of_seven (n q t : ℤ) (hq : 1 ≤ q) (hn : 7*q+2 ≤ n)
    (ht : (q+1)*t ≤ n) : 0 < smallMargin n q t := by
  have hc : 0 < coarse n q := by
    have h := coarse_positive (q-1) (n-(7*q+2)) (by omega) (by omega)
    rw [show q-1+1=q by omega, show 7*q+2+(n-(7*q+2))=n by omega] at h
    exact h
  have hi : smallMargin n q t = coarse n q +
      432*(H n q-3)^3*(n-(q+1)*t) + 58*(H n q)^2*(n-2)*(P n q t)^2 := by
    simp only [smallMargin, coarse, A, H, V, P]
    ring
  rw [hi]
  have h1 : 0 ≤ H n q - 3 := by unfold H; omega
  have h2 : 0 ≤ n - (q+1)*t := by omega
  have h3 : 0 ≤ n - 2 := by omega
  positivity

theorem case_42 (q : ℤ) (hq : 1 ≤ q) :
    if 2 ≤ q then 0 < largeMargin (4*q+2) q 2 else 0 < smallMargin (4*q+2) q 2 := by
  split
  · obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ q = u+2 := ⟨q-2, by omega, by omega⟩
    simp only [largeMargin, A, V, H, P]
    ring_nf
    positivity
  · have h : q ≤ 1 := by omega
    interval_cases q
    decide +kernel

theorem case_52 (q : ℤ) (hq : 1 ≤ q) :
    if 3 ≤ q then 0 < largeMargin (5*q+2) q 2 else 0 < smallMargin (5*q+2) q 2 := by
  split
  · obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ q = u+3 := ⟨q-3, by omega, by omega⟩
    simp only [largeMargin, A, V, H, P]
    ring_nf
    positivity
  · have h : q ≤ 2 := by omega
    interval_cases q <;> decide +kernel

theorem case_53 (q : ℤ) (hq : 1 ≤ q) :
    if 3 ≤ q then 0 < largeMargin (5*q+3) q 3 else 0 < smallMargin (5*q+3) q 3 := by
  split
  · obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ q = u+3 := ⟨q-3, by omega, by omega⟩
    simp only [largeMargin, A, V, H, P]
    ring_nf
    positivity
  · have h : q ≤ 2 := by omega
    interval_cases q <;> decide +kernel

theorem case_62 (q : ℤ) (hq : 1 ≤ q) :
    if 6 ≤ q then 0 < largeMargin (6*q+2) q 2 else 0 < smallMargin (6*q+2) q 2 := by
  split
  · obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ q = u+6 := ⟨q-6, by omega, by omega⟩
    simp only [largeMargin, A, V, H, P]
    ring_nf
    positivity
  · have h : q ≤ 5 := by omega
    interval_cases q <;> decide +kernel

theorem case_63 (q : ℤ) (hq : 1 ≤ q) :
    if 7 ≤ q then 0 < largeMargin (6*q+3) q 3 else 0 < smallMargin (6*q+3) q 3 := by
  split
  · obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ q = u+7 := ⟨q-7, by omega, by omega⟩
    simp only [largeMargin, A, V, H, P]
    ring_nf
    positivity
  · have h : q ≤ 6 := by omega
    interval_cases q <;> decide +kernel

theorem case_64 (q : ℤ) (hq : 1 ≤ q) :
    if 8 ≤ q then 0 < largeMargin (6*q+4) q 4 else 0 < smallMargin (6*q+4) q 4 := by
  split
  · obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ q = u+8 := ⟨q-8, by omega, by omega⟩
    simp only [largeMargin, A, V, H, P]
    ring_nf
    positivity
  · have h : q ≤ 7 := by omega
    interval_cases q <;> decide +kernel


/-- Decide which margin is strictly positive in every case with both transfers. -/
theorem choice (n r q t : ℤ) (hn : n = r*q+t) (hq : 1 ≤ q)
    (ht : 2 ≤ t) (htr : t ≤ r-2) :
    if (r = 4 ∧ 2 ≤ q) ∨ (r = 5 ∧ 3 ≤ q) ∨ (r = 6 ∧ t+4 ≤ q)
    then 0 < largeMargin n q t else 0 < smallMargin n q t := by
  by_cases hr : 7 ≤ r
  · rw [ite_eq_right (by omega)]
    have hb : 0 ≤ (r-7)*q := mul_nonneg (by omega) (by omega)
    have hc : 0 ≤ (r-t)*q := mul_nonneg (by omega) (by omega)
    apply small_of_seven n q t hq
    · rw [sub_mul] at hb
      omega
    · rw [sub_mul, mul_comm t q] at hc
      rw [add_mul, one_mul]
      omega
  subst n
  have cases : (r=4 ∧ t=2) ∨ (r=5 ∧ t=2) ∨ (r=5 ∧ t=3) ∨ (r=6 ∧ t=2) ∨ (r=6 ∧ t=3) ∨ (r=6 ∧ t=4) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa using case_42 q hq
  · simpa using case_52 q hq
  · simpa using case_53 q hq
  · simpa using case_62 q hq
  · simpa using case_63 q hq
  · simpa using case_64 q hq

end RunnerUp.Choice
