module

public import RunnerUp.Omitted
public import RunnerUp.Expansion
public import RunnerUp.Offsets
public import Turan.Balance
public import Choice

/-!
# Comparing moves from the two repeated part sizes

We subtract the unrestricted expansions and correct for the change in
omitted triples. The signed remainder bounds give the two integer margins
of the choice certificate. Their signs determine a strict comparison.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph TripletTuran

variable {n r q t : ℕ}

private def approximation (n q H P : ℝ) : ℝ :=
  36*(H-3)^3 * (9*H^2*(n-4*q+1) - 6*H*n*(n-2) - 2*(n*(n-3)*(2*q+1)-3*P))

private def varianceSum (n k P : ℝ) : ℝ :=
  (n-2)*(n*(n+8*k)-P^2)

private theorem choice_real (hn : n = r*q+t) (hpos : 1 ≤ q)
    (hq : q = n/r) (ht : t = n%r) (ht₁ : 2 ≤ t) (ht₂ : t+2 ≤ r) :
    let H := 2*(n:ℝ)-2*q-1
    let P := (n:ℝ)-2*((q:ℝ)+1)*t-4
    let A := approximation n q H P
    let S := varianceSum n ((q:ℝ)-1) P
    let J := varianceSum n ((q:ℝ)+2) P
    if selected n r = q+1
    then 0 < -A - H^2*(49*S + 9*J)
    else 0 < A - H^2*(49*J + 9*S) := by
  let large := (r=4 ∧ 2≤q) ∨ (r=5 ∧ 3≤q) ∨ (r=6 ∧ t+4≤q)
  have he : selected n r = q+1 ↔ large := by
    unfold selected large
    rw [← hq, ← ht]
    dsimp only
    split <;> omega
  have hc := Choice.choice n r q t (by exact_mod_cast hn) (by exact_mod_cast hpos)
    (by exact_mod_cast ht₁) (by omega)
  dsimp only
  split_ifs at hc ⊢ with h h' h'
  · have hh : (0:ℝ) < (Choice.largeMargin n q t : ℝ) := by exact_mod_cast hc
    simp only [Choice.largeMargin, Choice.A, Choice.P, Choice.H, Choice.V] at hh
    push_cast at hh
    exact hh
  · have := he.mp h
    unfold large at this
    omega
  · exfalso
    apply h
    exact he.mpr (by unfold large; omega)
  · have hh : (0:ℝ) < (Choice.smallMargin n q t : ℝ) := by exact_mod_cast hc
    simp only [Choice.smallMargin, Choice.A, Choice.P, Choice.H, Choice.V] at hh
    push_cast at hh
    exact hh

private theorem scale_error {V H ρ : ℝ} (hH : 9 ≤ H)
    (hl : -V/(36*(H-3)^3) ≤ ρ) (hu : ρ ≤ 49*V/(324*(H-3)^3)) :
    -9*H^2*V ≤ 324*H^2*(H-3)^3*ρ ∧ 324*H^2*(H-3)^3*ρ ≤ 49*H^2*V := by
  have hh : 0 < H-3 := by linarith
  rw [div_le_iff₀ (by positivity)] at hl
  rw [le_div_iff₀ (by positivity)] at hu
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg H)]
  · linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg H)]

set_option maxHeartbeats 1000000 in
private theorem approximation_identity (n q H P : ℝ) (hH : 9 ≤ H) :
    let S := varianceSum n (q-1) P
    let J := varianceSum n (q+2) P
    let X := n*(n-3)*(P+24*(q-1))-P^3+3*P*(n+8*(q-1))
    let Y := n*(n-3)*(P-24*(q+2))-P^3+3*P*(n+8*(q+2))
    324*H^2*(H-3)^3 * (n-4*q+1 + S/(36*H) - J/(36*H) -
      X/(108*H^2) + Y/(108*H^2)) = approximation n q H P := by
  have hp : 0 < H := by linarith
  dsimp only [varianceSum, approximation]
  field_simp
  ring

private theorem compare_sign (L : Prop) [Decidable L] (u v H A S J ρ σ : ℝ)
    (hH : 9 ≤ H)
    (he : 324*H^2*(H-3)^3*((u-v)-(ρ-σ)) = A)
    (hs : -S/(36*(H-3)^3) ≤ ρ) (hs' : ρ ≤ 49*S/(324*(H-3)^3))
    (hj : -J/(36*(H-3)^3) ≤ σ) (hj' : σ ≤ 49*J/(324*(H-3)^3))
    (hc : if L then 0 < -A - H^2*(49*S + 9*J) else 0 < A - H^2*(49*J + 9*S)) :
    if L then u < v else v < u := by
  have hh : 0 < H-3 := by linarith
  have hp : 0 < H := by linarith
  obtain ⟨hl₁,hu₁⟩ := scale_error hH hs hs'
  obtain ⟨hl₂,hu₂⟩ := scale_error hH hj hj'
  split_ifs at hc ⊢ <;>
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 324*H^2*(H-3)^3 by positivity)
  · linarith only [hu₁,hl₂,he,hc]
  · linarith only [hl₁,hu₂,he,hc]

private theorem expanded_sign (L : Prop) [Decidable L] (q H P : ℝ) (hH : 9 ≤ H)
    (G J : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (hs : scoreExpansion G H P ((n:ℝ)+8*(q-1)) (P+24*(q-1)))
    (hj : scoreExpansion J H P ((n:ℝ)+8*(q+2)) (P-24*(q+2)))
    (ho : (allScore J - index J)/Real.sqrt 3 - (allScore G - index G)/Real.sqrt 3 =
      (n:ℝ)-4*q+1)
    (hc : let A := approximation n q H P
          let Vs := varianceSum n (q-1) P
          let Vj := varianceSum n (q+2) P
          if L then 0 < -A-H^2*(49*Vs+9*Vj) else 0 < A-H^2*(49*Vj+9*Vs)) :
    if L then index G < index J else index J < index G := by
  obtain ⟨ρ,hs₁,hs₂,hs₃⟩ := hs
  obtain ⟨σ,hj₁,hj₂,hj₃⟩ := hj
  have he : 324*H^2*(H-3)^3 *
      ((index G/Real.sqrt 3-index J/Real.sqrt 3)-(ρ-σ)) = approximation n q H P := by
    rw [← approximation_identity n q H P hH]
    congr 1
    rw [sub_div, sub_div] at ho
    unfold varianceSum
    linarith only [ho,hs₁,hj₁]
  have h := compare_sign L _ _ _ _ _ _ _ _ hH he hs₂ hs₃ hj₂ hj₃ hc
  simpa only [div_lt_div_iff_of_pos_right (by positivity : 0 < Real.sqrt 3)] using h

/-- When both sizes repeat, the selected move strictly outperforms the
other move, independently of the vertex and color labels. -/
theorem choice_compare (hr : 3 ≤ r) (hrn : r ≤ n) (hq : q = n/r) (ht : t = n%r)
    (ht₁ : 2 ≤ t) (ht₂ : t+2 ≤ r) (b c : Fin n → Fin r) (x y : Fin n)
    (i j k l : Fin r) (hb : Balanced (part b)) (hc : Balanced (part c))
    (hx : b x=i) (hy : c y=k) (hij : i≠j) (hkl : k≠l) (hi : part b i=q) (hj : part b j=q)
    (hk : part c k=q+1) (hl : part c l=q+1) :
    if selected n r=q+1
    then index (multi (recolor b x j)) < index (multi (recolor c y l))
    else index (multi (recolor c y l)) < index (multi (recolor b x j)) := by
  have hn : n = r*q+t := by rw [hq, ht, add_comm, Nat.mod_add_div]
  have hpos : 1 ≤ q := by rw [hq]; exact Nat.div_pos hrn (by omega)
  have hH : 9 ≤ 2*(n:ℝ)-2*q-1 := by
    have hu := Nat.mul_le_mul_right q (show 4 ≤ r by omega)
    have hv : 4*(q:ℝ)+2 ≤ (n:ℝ) := by
      exact_mod_cast (show 4*q+2 ≤ n by omega)
    have hw : (1:ℝ) ≤ q := by exact_mod_cast hpos
    linarith
  obtain ⟨hs, hs₁, hs₂, hs₃⟩ := offsets_small hr hrn hq ht b x i j hb hx hij hi hj
  obtain ⟨hu, hu₁, hu₂, hu₃⟩ := offsets_large hr hrn hq ht c y k l hc hy hkl hk hl
  rw [hs₁] at hs₃
  rw [hu₁] at hu₃
  have hS := allScore_expansion (multi (recolor b x j)) _ _ _ _ hH _
    (fun v => rfl) (Or.inl hs) hs₁ hs₂ hs₃
  have hJ := allScore_expansion (multi (recolor c y l)) _ _ _ _ hH _
    (fun v => rfl) (Or.inr hu) hu₁ hu₂ hu₃
  refine expanded_sign (selected n r = q+1) q _ _ hH _ _ hS hJ ?_
    (choice_real hn hpos hq ht ht₁ ht₂)
  have he : (allScore (multi b)-index (multi b))/Real.sqrt 3 =
      (allScore (multi c)-index (multi c))/Real.sqrt 3 := by
    rw [omitted_multi, omitted_multi]
    exact balanced_sums _ _ (sum_part b) (sum_part c) hb hc
      (fun a => (a:ℝ) * ((a:ℝ)-1) * ((a:ℝ)-2) / 6 * ((n:ℝ)-a))
  have hs' := omitted_move b x i j hx hij hi hj
  have hj' := omitted_move c y k l hy hkl hk hl
  push_cast at hj'
  linarith only [he, hs', hj']

end RunnerUp
