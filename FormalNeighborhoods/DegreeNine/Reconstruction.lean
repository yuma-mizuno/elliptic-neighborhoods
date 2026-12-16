module

public import FormalNeighborhoods.DegreeNine.Theta.BracketSpan
public import FormalNeighborhoods.Formal.Wall.Value

/-!
# Uniqueness and recursive reconstruction in degree nine

The bracket spanning property determines the new row from the lower rows.
Any solution with the prescribed initial row agrees with every finite
prefix of the recursion.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

theorem value_injective (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) :
    Function.Injective (value τ hτ m) := by
  intro x y hxy
  have he (r : Vec (9*m)) : FormalNeighborhoods.wallValue (d := data τ hτ) (Pi.single m r) m =
      value τ hτ m r := by rw [← value_eq, Pi.single_eq_same]
  simpa only [Pi.single_eq_same] using
    FormalNeighborhoods.wallValue_row_injective ((he x).trans (hxy.trans (he y).symm))

theorem below_congr {w v : Walls} {m : ℕ} (h : ∀ j < m, w j = v j) :
    below w m = below v m := by
  funext j
  by_cases hj : j < m
  · simp [below, hj, h j hj]
  · simp [below, hj]

/-- The polar system only sees rows strictly below the height being solved. -/
theorem isNextRow_congr {τ : ℂ} {hτ : 0 < τ.im} {w v : Walls} {m : ℕ} {x : Vec (9*m)}
    (h : ∀ j < m, w j = v j) :
    IsNextRow τ hτ w m x ↔ IsNextRow τ hτ v m x := by
  unfold IsNextRow
  rw [below_congr h]

/-- Spanning by theta brackets makes the next wall row unique under the same lower wall data. -/
theorem IsNextRow.unique {τ : ℂ} {hτ : 0 < τ.im}
    {w : Walls} {m : ℕ} (hm : 2 ≤ m) {x y : Vec (9*m)}
    (hx : IsNextRow τ hτ w m x) (hy : IsNextRow τ hτ w m y) : x = y := by
  apply value_injective τ hτ m
  apply LinearMap.ext_on (brackets_span τ hτ m hm)
  intro u hu
  obtain ⟨a, b, f, g, ha, hb, hab, hu⟩ := hu
  obtain ⟨⟨U, hU⟩, ⟨V, hV⟩, Bₓ, hBₓ, hx⟩ := hx a b ha hb hab f g
  obtain ⟨_, _, Bᵧ, hBᵧ, hy⟩ := hy a b ha hb hab f g
  have hxu : Bₓ = u := Subtype.ext (hBₓ.trans hu.symm)
  have hyu : Bᵧ = u := Subtype.ext (hBᵧ.trans hu.symm)
  subst Bₓ
  subst Bᵧ
  exact (hx U V hU hV).trans (hy U V hU hV).symm

/-- Every solution of a finite prefix agrees with the recursive construction through
that prefix. No solvability assumption is needed at later heights. -/
theorem walls_eq_below {τ : ℂ} {hτ : 0 < τ.im} {v : Walls} {M : ℕ} (h₁ : v 1 = seed)
    (prevRows : ∀ j, 2 ≤ j → j < M → IsNextRow τ hτ v j (v j)) :
    ∀ m < M, walls τ m = v m := by
  simp only [walls, dite_eq_left hτ]
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hM
    match m with
    | 0 =>
      funext i
      exact Fin.elim0 i
    | 1 => simpa only [build] using h₁.symm
    | n+2 =>
      let prev : Walls := fun j ↦ if j < n+2 then build τ hτ j else 0
      have hprefix : ∀ j < n+2, prev j = v j := by
        intro j hj
        simpa [prev, hj] using ih j hj (hj.trans hM)
      have hm : 2 ≤ n+2 := by omega
      have hn : IsNextRow τ hτ prev (n+2) (v (n+2)) := (isNextRow_congr hprefix).mpr (prevRows _ hm hM)
      rw [build]
      change Classical.epsilon (IsNextRow τ hτ prev (n+2)) = v (n+2)
      exact IsNextRow.unique hm (Classical.epsilon_spec ⟨_, hn⟩) hn

end DegreeNine
