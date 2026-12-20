module

public import RunnerUp.Move
public import Turan.Balance

/-!
# Uniqueness of a one-vertex move of given sizes

Part sizes determine a complete multipartite graph up to isomorphism.
We match the colours by size, then match the vertices by colour.
Both matchings allow empty colour classes.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph Finset

variable {n r : ℕ}

/-- Matching each part size with equal multiplicity gives a permutation of colours. -/
theorem part_perm (c d : Fin n → Fin r)
    (h : ∀ φ : ℕ → ℝ, (∑ i, φ (part c i)) = ∑ i, φ (part d i)) :
    ∃ π : Equiv.Perm (Fin r), ∀ i, part c i = part d (π i) := by
  have eq (a : ℕ) :
      Fintype.card {i // part c i = a} = Fintype.card {i // part d i = a} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have he := h (fun k => if k = a then 1 else 0)
    rw [sum_boole, sum_boole] at he
    exact_mod_cast he
  let e (a : ℕ) := Fintype.equivOfCardEq (eq a)
  exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

/-- A colour permutation preserving the sizes lifts to an isomorphism of graphs. -/
theorem multi_iso_of_perm (c d : Fin n → Fin r) (π : Equiv.Perm (Fin r))
    (h : ∀ i, part c i = part d (π i)) : Nonempty (multi c ≃g multi d) := by
  have eq (i : Fin r) :
      Fintype.card {x // π (c x) = i} = Fintype.card {y // d y = i} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [← π.eq_symm_apply]
    exact (h (π.symm i)).trans (by rw [π.apply_symm_apply]; rfl)
  let e (i : Fin r) := Fintype.equivOfCardEq (eq i)
  refine ⟨⟨Equiv.ofFiberEquiv (f := π ∘ c) (g := d) e, ?_⟩⟩
  intro u v
  change d _ ≠ d _ ↔ c u ≠ c v
  have hm := Equiv.ofFiberEquiv_map (f := π ∘ c) (g := d) e
  rw [hm, hm]
  exact not_congr π.apply_eq_iff_eq

/-- Moving between the same ordered pair of sizes in balanced partitions gives
the same graph up to isomorphism, independently of labels and the moved vertex. -/
theorem move_iso (c d : Fin n → Fin r) (x y : Fin n) (i j k l : Fin r)
    (hc : Balanced (part c)) (hd : Balanced (part d)) (hx : c x = i) (hy : d y = k)
    (hij : i ≠ j) (hkl : k ≠ l) (hi : part c i = part d k) (hj : part c j = part d l) :
    Nonempty (multi (recolor c x j) ≃g multi (recolor d y l)) := by
  have eq (φ : ℕ → ℝ) :
      (∑ a, φ (part (recolor c x j) a)) = ∑ a, φ (part (recolor d y l) a) := by
    have hs := balanced_sums _ _ (sum_part c) (sum_part d) hc hd φ
    have h₁ := move_sum c x i j hx hij φ
    have h₂ := move_sum d y k l hy hkl φ
    rw [hi, hj, hs] at h₁
    exact sub_right_inj.mp (h₁.trans h₂.symm)
  obtain ⟨π, hπ⟩ := part_perm _ _ eq
  exact multi_iso_of_perm _ _ π hπ

/-- The nondecreasing pair of sizes in a balanced bipartition. -/
theorem two_sizes (c : Fin n → Fin 2) (i j : Fin 2) (hc : Balanced (part c))
    (hij : i ≠ j) (hle : part c i ≤ part c j) :
    part c i = n / 2 ∧ part c j = n - n / 2 := by
  have hu : ({i, j} : Finset (Fin 2)) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_pair hij, card_univ, Fintype.card_fin])
  have hs := sum_part c
  rw [← hu, sum_pair hij, Fintype.card_fin] at hs
  have := hc j i
  omega

end RunnerUp
