module

public import RunnerUp.Compare

/-!
# The best transfer of a vertex between equally large parts

Isomorphism handles two moves from parts of the same size. Two different
sizes can compete only when both repeat. In that case the signed comparison
is strict.
-/

@[expose] public section
noncomputable section
namespace RunnerUp
open TSO SimpleGraph TripletTuran

variable {n r : ℕ}

/-- The selected transfer beats every nonisomorphic equal-size transfer. -/
theorem selected_best (hr : 3 ≤ r) (hrn : r ≤ n)
    (b c : Fin n → Fin r) (x y : Fin n) (i j k l : Fin r)
    (hb : Balanced (part b)) (hc : Balanced (part c)) (hx : b x=i) (hy : c y=k)
    (hij : i≠j) (hkl : k≠l) (hp : part b i = part b j)
    (hk : part c k=selected n r) (hl : part c l=selected n r) :
    Nonempty (multi (recolor b x j) ≃g multi (recolor c y l)) ∨
      index (multi (recolor b x j)) < index (multi (recolor c y l)) := by
  by_cases he : part b i = part c k
  · exact Or.inl (move_iso b c x y i j k l hb hc hx hy hij hkl he (by omega))
  right
  have h₁ := repeated_size hr hrn b i j hb hij hp
  have h₂ := repeated_size hr hrn c k l hc hkl (hk.trans hl.symm)
  have ht₁ : 2 ≤ n%r := by omega
  have ht₂ : n%r+2 ≤ r := by omega
  by_cases hs : selected n r = n/r+1
  · have hh := choice_compare hr hrn rfl rfl ht₁ ht₂ b c x y i j k l hb hc hx hy hij hkl
      (by omega) (by omega) (hk.trans hs) (hl.trans hs)
    rwa [ite_eq_left hs] at hh
  · have hh := choice_compare hr hrn rfl rfl ht₁ ht₂ c b y x k l i j hc hb hy hx hkl hij
      (by omega) (by omega) (by omega) (by omega)
    rwa [ite_eq_right hs] at hh

end RunnerUp
