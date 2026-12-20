module

public import Turan.Model

@[expose] public section

/-!
# Realizing the selected pair of parts

The canonical Turán graph uses residues for colors. The first `n % r`
colors appear in one extra block. This lets us exhibit two specific colors
of the prescribed size, as well as a vertex in the first of them.
-/

namespace RunnerUp
open TSO Finset

/-- Size of each of the two parts used for the move when there are at
least three parts. If the smaller size occurs once we must use the larger
size. Otherwise the three threshold cases apply only if both sizes repeat. -/
def selected (n r : ℕ) : ℕ :=
  let q := n / r
  let t := n % r
  if r - t = 1 ∨ (2 ≤ t ∧
      ((r = 4 ∧ 2 ≤ q) ∨ (r = 5 ∧ 3 ≤ q) ∨ (r = 6 ∧ t + 4 ≤ q)))
  then q + 1 else q

variable {n r : ℕ}

/-- A residue class has an extra element exactly when its label is below
the remainder. The formula also allows empty classes. -/
theorem color_part (n r : ℕ) (hr : 0 < r) (i : Fin r) :
    part (colors n r hr) i = if i.val < n % r then n / r + 1 else n / r := by
  let size := if i.val < n % r then n / r + 1 else n / r
  have hn := Nat.mod_add_div n r
  have hm := Nat.mod_lt n hr
  have bound (k : ℕ) : i.val + r * k < n ↔ k < size := by
    have low (h : k < n / r) : i.val + r * k < n := by
      have ha := Nat.mul_le_mul_left r (show k + 1 ≤ n / r by omega)
      rw [Nat.mul_succ] at ha
      omega
    have high (h : n / r < k) : n ≤ i.val + r * k := by
      have ha := Nat.mul_le_mul_left r (show n / r + 1 ≤ k by omega)
      rw [Nat.mul_succ] at ha
      omega
    unfold size
    split <;> rcases lt_trichotomy k (n / r) with h | rfl | h
    all_goals first | exact iff_of_true (low h) (by omega)
                    | exact iff_of_false (not_lt.mpr (high h)) (by omega)
                    | omega
  change part (colors n r hr) i = size
  apply le_antisymm
  · refine le_trans (b := #(range size)) ?_ (card_range _).le
    apply card_le_card_of_injOn (fun v : Fin n => v.val / r)
    · intro v hv
      have hc : v.val % r = i.val := congrArg Fin.val (mem_filter.mp hv).2
      refine mem_range.mpr ((bound _).mp ?_)
      rw [← hc, Nat.mod_add_div]
      exact v.isLt
    · intro v hv w hw he
      have hc : v.val % r = w.val % r := congrArg Fin.val
        ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)
      change v.val / r = w.val / r at he
      exact Fin.ext ((Nat.mod_add_div v.val r).symm.trans (by rw [hc, he, Nat.mod_add_div]))
  · let embed (k : Fin size) : Fin n := ⟨i.val + r * k.val, (bound k.val).mpr k.isLt⟩
    refine le_trans (b := #(univ : Finset (Fin size))) (by simp) ?_
    apply card_le_card_of_injOn embed
    · intro k _
      refine mem_filter.mpr ⟨mem_univ _, Fin.ext ?_⟩
      exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt i.isLt)
    · intro k _ l _ hkl
      have h : i.val + r * k.val = i.val + r * l.val := congrArg Fin.val hkl
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel h))

/-- The selected transfer is available on the canonical Turán graph.
The first two colors suffice for a large pair, the first two colors
after the remainder for a small pair. -/
theorem selected_parts (hr : 3 ≤ r) (hrn : r ≤ n) :
    let c := colors n r (by omega)
    ∃ (x : Fin n) (i j : Fin r), c x = i ∧ i ≠ j ∧
      part c i = selected n r ∧ part c j = selected n r := by
  have hr0 : 0 < r := by omega
  have ht := Nat.mod_lt n hr0
  have witness (i : Fin r) : colors n r hr0 (Fin.castLE hrn i) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  dsimp only [selected]
  split
  · have h : 2 ≤ n % r := by omega
    let i : Fin r := ⟨0, by omega⟩
    let j : Fin r := ⟨1, by omega⟩
    refine ⟨_, i, j, witness i, ?_, ?_, ?_⟩
    · exact fun he => Nat.zero_ne_one (congrArg Fin.val he)
    · rw [color_part, ite_eq_left (show i.val < n % r by dsimp [i]; omega)]
    · rw [color_part, ite_eq_left (show j.val < n % r by dsimp [j]; omega)]
  · let i : Fin r := ⟨n % r, ht⟩
    let j : Fin r := ⟨n % r + 1, by omega⟩
    refine ⟨_, i, j, witness i, ?_, ?_, ?_⟩
    · exact fun he => Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Fin.val he)
    · rw [color_part, ite_eq_right (show ¬i.val < n % r by dsimp [i]; omega)]
    · rw [color_part, ite_eq_right (show ¬j.val < n % r by dsimp [j]; omega)]

end RunnerUp
