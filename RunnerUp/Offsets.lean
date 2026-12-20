module

public import RunnerUp.MoveIso
public import RunnerUp.Parts
public import RunnerUp.Scalar

/-!
# Offsets for the two possible moves

For n = rq + t, the offset of a vertex of degree d is 2d − (2n − 2q − 1).
On the balanced partition each offset is 1 or −1. A move introduces
one more possible offset, whose multiplicity determines the second
moment and the difference between the third and first moments.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO Finset

variable {n r q t : ℕ}

private theorem to_residues (hr : 0 < r) (b : Fin n → Fin r) (hb : Balanced (part b)) :
    ∃ π : Equiv.Perm (Fin r), ∀ i, part b i =
      if (π i).val < n % r then n / r + 1 else n / r := by
  let c := colors n r hr
  obtain ⟨π, hπ⟩ := part_perm b c
    (balanced_sums _ _ (sum_part b) (sum_part c) hb (colors_balanced n r hr))
  exact ⟨π, fun i => (hπ i).trans (color_part _ _ _ _)⟩

/-- Two classes of the smaller size require two labels outside the remainder.
Two classes of the larger size require two labels inside it. -/
theorem repeated_size (hr : 3 ≤ r) (_hrn : r ≤ n) (b : Fin n → Fin r) (i j : Fin r)
    (hb : Balanced (part b)) (hij : i ≠ j) (hp : part b i = part b j) :
    (part b i = n/r ∧ n%r+2 ≤ r) ∨ (part b i = n/r+1 ∧ 2 ≤ n%r) := by
  obtain ⟨π, hπ⟩ := to_residues (by omega) b hb
  have hne : (π i).val ≠ (π j).val := fun he => hij (π.injective (Fin.ext he))
  rw [hπ i, hπ j] at hp
  rw [hπ i]
  split_ifs at hp ⊢ <;> omega

private theorem balanced_range (hr : 0 < r) (hq : q = n/r)
    (b : Fin n → Fin r) (hb : Balanced (part b)) (i : Fin r) :
    part b i = q ∨ part b i = q+1 := by
  obtain ⟨π, hπ⟩ := to_residues hr b hb
  rw [hπ i, hq]
  split <;> simp

private theorem balanced_offsets (hr : 0 < r) (hq : q = n/r) (ht : t = n%r)
    (b : Fin n → Fin r) (hb : Balanced (part b)) (φ : ℝ → ℝ) :
    (∑ k, (part b k : ℝ) * φ (2*(q:ℝ) - 2*part b k + 1)) =
      (n:ℝ)*φ 1 + t*((q:ℝ)+1)*(φ (-1) - φ 1) := by
  have hs : ∑ k, (part b k : ℝ) = n := by
    rw [← Nat.cast_sum, sum_part, Fintype.card_fin]
  have hsum : (n:ℝ) - r*(q:ℝ) = t := by
    apply sub_eq_iff_eq_add.mpr
    exact_mod_cast (show n = t+r*q by rw [hq, ht, Nat.mod_add_div])
  calc
    _ = ∑ k, ((part b k : ℝ)*φ 1 +
          ((part b k : ℝ)-q)*((q:ℝ)+1)*(φ (-1) - φ 1)) := by
      refine sum_congr rfl fun k _ => ?_
      rcases balanced_range hr hq b hb k with h | h
      · rw [h, show 2*(q:ℝ) - 2*q + 1 = 1 by ring]
        ring
      · rw [h, Nat.cast_add, Nat.cast_one, show 2*(q:ℝ) - 2*(q+1) + 1 = -1 by ring]
        ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, sum_sub_distrib,
        hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]

private theorem moved_offsets {p : ℕ} (hr : 0 < r) (hq : q = n/r) (ht : t = n%r)
    (b : Fin n → Fin r) (x : Fin n) (i j : Fin r)
    (hb : Balanced (part b)) (hx : b x = i) (hij : i ≠ j) (hi : part b i = p)
    (hj : part b j = p) (φ : ℝ → ℝ) :
    (∑ v, φ (2 * ((multi (recolor b x j)).degree v : ℝ) - (2*(n:ℝ) - 2*q - 1))) =
      (n:ℝ)*φ 1 + t*((q:ℝ)+1)*(φ (-1) - φ 1) -
      2*p*φ (2*(q:ℝ) - 2*p + 1) +
      ((p:ℝ)-1)*φ (2*(q:ℝ) - 2*p + 3) + ((p:ℝ)+1)*φ (2*(q:ℝ) - 2*p - 1) := by
  have hp : 1 ≤ p := hi ▸ (card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩ : 0 < part b i)
  have he := move_sum b x i j hx hij (fun a => (a:ℝ) * φ (2*(q:ℝ) - 2*a + 1))
  rw [hi, hj, Nat.cast_sub hp, Nat.cast_add, Nat.cast_one, balanced_offsets hr hq ht b hb φ,
    show 2*(q:ℝ)-2*(p-1)+1 = 2*(q:ℝ)-2*p+3 by ring,
    show 2*(q:ℝ)-2*(p+1)+1 = 2*(q:ℝ)-2*p-1 by ring] at he
  let c := recolor b x j
  rw [sum_multi c (fun d => φ (2*(d:ℝ) - (2*(n:ℝ)-2*q-1))), Fintype.card_fin]
  calc
    _ = ∑ k, (part c k : ℝ) * φ (2*(q:ℝ) - 2*part c k + 1) := by
      refine sum_congr rfl fun k _ => ?_
      have hk : part c k ≤ n := by
        simpa [part] using (card_filter_le univ (fun v => c v = k))
      rw [Nat.cast_sub hk]
      congr 2
      ring
    _ = _ := by unfold c; linarith only [he]

/-- Detect an out-of-range entry by summing a nonnegative test function. -/
private theorem test_support (z : Fin n → ℝ) (P : ℝ → Prop)
    (h : ∀ φ : ℝ → ℝ, (∀ a, P a → φ a = 0) → (∑ v, φ (z v)) = 0) :
    ∀ v, P (z v) := by
  classical
  let φ : ℝ → ℝ := fun a => if P a then 0 else 1
  have he := h φ (fun a ha => ite_eq_left ha)
  intro v
  have hv := single_le_sum (f := fun u => φ (z u))
    (fun u (_ : u ∈ univ) => by unfold φ; split <;> norm_num) (mem_univ v)
  rw [he] at hv
  by_contra hn
  norm_num [φ, hn] at hv

/-- Move a vertex between two classes of size q. Only the q−1 vertices
left in the source class have an offset of absolute value three. -/
theorem offsets_small (hr : 3 ≤ r) (_hrn : r ≤ n) (hq : q = n/r) (ht : t = n%r)
    (b : Fin n → Fin r) (x : Fin n) (i j : Fin r)
    (hb : Balanced (part b)) (hx : b x = i) (hij : i ≠ j) (hi : part b i = q)
    (hj : part b j = q) :
    let z := fun v => 2 * ((multi (recolor b x j)).degree v : ℝ) - (2*(n:ℝ)-2*q-1)
    (∀ v, Scalar.small (z v)) ∧ (∑ v, z v) = (n:ℝ) - 2*((q:ℝ)+1)*t - 4 ∧
      (∑ v, (z v)^2) = (n:ℝ) + 8*((q:ℝ)-1) ∧
      (∑ v, (z v)^3) = (∑ v, z v) + 24*((q:ℝ)-1) := by
  intro z
  have h := moved_offsets (by omega) hq ht b x i j hb hx hij hi hj
  simp only [sub_self, zero_add, zero_sub] at h
  have h₁ := h (fun a => a)
  refine ⟨test_support z Scalar.small ?_, ?_, ?_, ?_⟩
  · intro φ hφ
    rw [show (∑ v, φ (z v)) = _ from h φ, hφ 1 (Or.inr (Or.inl rfl)),
      hφ (-1) (Or.inl rfl), hφ 3 (Or.inr (Or.inr rfl))]
    ring
  · unfold z; rw [h₁]; ring
  · unfold z; rw [h (fun a => a^2)]; ring
  · unfold z; rw [h (fun a => a^3), h₁]; ring

/-- Move a vertex between two classes of size q+1. Only the q+2 vertices
now in the destination class have an offset of absolute value three. -/
theorem offsets_large (hr : 3 ≤ r) (_hrn : r ≤ n) (hq : q = n/r) (ht : t = n%r)
    (b : Fin n → Fin r) (x : Fin n) (i j : Fin r)
    (hb : Balanced (part b)) (hx : b x = i) (hij : i ≠ j) (hi : part b i = q+1)
    (hj : part b j = q+1) :
    let z := fun v => 2 * ((multi (recolor b x j)).degree v : ℝ) - (2*(n:ℝ)-2*q-1)
    (∀ v, Scalar.large (z v)) ∧ (∑ v, z v) = (n:ℝ) - 2*((q:ℝ)+1)*t - 4 ∧
      (∑ v, (z v)^2) = (n:ℝ) + 8*((q:ℝ)+2) ∧
      (∑ v, (z v)^3) = (∑ v, z v) - 24*((q:ℝ)+2) := by
  intro z
  have h := moved_offsets (by omega) hq ht b x i j hb hx hij hi hj
  simp only [Nat.cast_add, Nat.cast_one, show 2*(q:ℝ)-2*(q+1)+1 = -1 by ring,
    show 2*(q:ℝ)-2*(q+1)+3 = 1 by ring, show 2*(q:ℝ)-2*(q+1)-1 = -3 by ring] at h
  have h₁ := h (fun a => a)
  refine ⟨test_support z Scalar.large ?_, ?_, ?_, ?_⟩
  · intro φ hφ
    rw [show (∑ v, φ (z v)) = _ from h φ, hφ 1 (Or.inr (Or.inr rfl)),
      hφ (-1) (Or.inr (Or.inl rfl)), hφ (-3) (Or.inl rfl)]
    ring
  · unfold z; rw [h₁]; ring
  · unfold z; rw [h (fun a => a^2)]; ring
  · unfold z; rw [h (fun a => a^3), h₁]; ring

end RunnerUp
