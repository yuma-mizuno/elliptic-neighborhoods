module

public import FormalNeighborhoods.DegreeNine.Plane.Model
public import Mathlib.NumberTheory.ModularForms.DedekindEta

/-!
# Uniqueness and recursive reconstruction in degree nine

The bracket spanning property determines the new row from the lower rows.
The lifting criterion and the plane cubic give a solution against which to
compare each finite prefix of the recursion.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

/-- Sections obtained by bracketing two positive heights with the given sum. -/
def bracketSet (τ : ℂ) (m : ℕ) : Set (Sections τ m) :=
  {u | ∃ (a b : ℕ) (f : Sections τ a) (g : Sections τ b),
    0 < a ∧ 0 < b ∧ a+b = m ∧ u.val = bracket a b f.val g.val}

/-- Every section of height at least two is a linear combination of brackets. -/
def BracketsSpan (τ : ℂ) : Prop :=
  ∀ m, 2 ≤ m → Submodule.span ℂ (bracketSet τ m) = ⊤

/-- The polar equations characterize walls that allow all leading sections to lift. -/
def LiftsIff (τ : ℂ) (hτ : 0 < τ.im) : Prop :=
  ∀ w, Lifts τ w ↔ ∀ m, 2 ≤ m → IsNextRow τ hτ w m (w m)

/-- The existence statement supplied by the cubic construction. -/
def PlaneCubic (τ : ℂ) (hτ : 0 < τ.im) : Prop :=
  ∃ w : Walls, w 1 = seed ∧ Nonempty (PlaneModel τ hτ w) ∧ Lifts τ w

theorem value_injective (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) :
    Function.Injective (value τ hτ m) := by
  intro x y hxy
  funext j
  let B := TauCeti.thetaSectionsBasis (Nat.zero_lt_of_lt j.isLt) hτ 0 0
  have eval_value (v : Vec (9*m)) : value τ hτ m v (B j) = v j / gaussian τ (9*m) j.val := by
    change (∑ i : Fin (9*m), (v i / gaussian τ (9*m) i.val) • B.coord i) (B j) = _
    simp [LinearMap.sum_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, mul_ite]
  have h := DFunLike.congr_fun hxy (B j)
  rw [eval_value, eval_value] at h
  exact (div_left_inj₀ (Function.Periodic.qParam_ne_zero _)).mp h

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
theorem IsNextRow.eq_of_bracketsSpan {τ : ℂ} {hτ : 0 < τ.im} (span : BracketsSpan τ)
    {w : Walls} {m : ℕ} (hm : 2 ≤ m) {x y : Vec (9*m)}
    (hx : IsNextRow τ hτ w m x) (hy : IsNextRow τ hτ w m y) : x = y := by
  apply value_injective τ hτ m
  apply LinearMap.ext_on (span m hm)
  intro u hu
  obtain ⟨a, b, f, g, ha, hb, hab, hu⟩ := hu
  obtain ⟨⟨U, hU⟩, ⟨V, hV⟩, Bₓ, hBₓ, hx⟩ := hx a b ha hb hab f g
  obtain ⟨_, _, Bᵧ, hBᵧ, hy⟩ := hy a b ha hb hab f g
  have hxu : Bₓ = u := Subtype.ext (hBₓ.trans hu.symm)
  have hyu : Bᵧ = u := Subtype.ext (hBᵧ.trans hu.symm)
  subst Bₓ
  subst Bᵧ
  exact (hx U V hU hV).trans (hy U V hU hV).symm

private theorem rows_eq_below {τ : ℂ} {hτ : 0 < τ.im} (span : BracketsSpan τ)
    {w v : Walls} (hw : w 1 = seed) (hv : v 1 = seed) {M : ℕ}
    (hw' : ∀ j, 2 ≤ j → j < M → IsNextRow τ hτ w j (w j))
    (hv' : ∀ j, 2 ≤ j → j < M → IsNextRow τ hτ v j (v j)) :
    ∀ j < M, w j = v j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    match j with
    | 0 =>
      funext i
      exact Fin.elim0 i
    | 1 => exact hw.trans hv.symm
    | n+2 =>
      have hn : 2 ≤ n+2 := by omega
      exact IsNextRow.eq_of_bracketsSpan span hn (hw' _ hn hj)
        ((isNextRow_congr (fun k hk ↦ (ih k hk (hk.trans hj)).symm)).mp (hv' _ hn hj))

theorem solves_eq_of_brackets_span {τ : ℂ} {hτ : 0 < τ.im} (span : BracketsSpan τ)
    {w v : Walls} (hw : Solves τ hτ w) (hv : Solves τ hτ v) : w = v := by
  funext j
  exact rows_eq_below span hw.1 hv.1 (fun k hk _ ↦ hw.2 k hk) (fun k hk _ ↦ hv.2 k hk)
    j (Nat.lt_succ_self j)

theorem unique_next_of_solves {τ : ℂ} {hτ : 0 < τ.im} (span : BracketsSpan τ)
    {v : Walls} (hv : Solves τ hτ v) (w : Walls) (m : ℕ) (hm : 2 ≤ m)
    (h₁ : w 1 = seed) (prev : ∀ j, 2 ≤ j → j < m → IsNextRow τ hτ w j (w j)) :
    ∃! x, IsNextRow τ hτ w m x := by
  have hprefix := rows_eq_below span h₁ hv.1 prev (fun j hj _ ↦ hv.2 j hj)
  have hn := (isNextRow_congr hprefix).mpr (hv.2 m hm)
  exact ⟨v m, hn, fun _ hx ↦ IsNextRow.eq_of_bracketsSpan span hm hx hn⟩

theorem unique_next_of_brackets_span_lifts_iff_plane_cubic
    {τ : ℂ} {hτ : 0 < τ.im} (span : BracketsSpan τ) (lift : LiftsIff τ hτ)
    (cubic : PlaneCubic τ hτ) (w : Walls) (m : ℕ) (hm : 2 ≤ m)
    (h₁ : w 1 = seed) (prev : ∀ j, 2 ≤ j → j < m → IsNextRow τ hτ w j (w j)) :
    ∃! x, IsNextRow τ hτ w m x := by
  obtain ⟨v, h₁v, _, hLv⟩ := cubic
  exact unique_next_of_solves span ⟨h₁v, (lift v).mp hLv⟩ w m hm h₁ prev

theorem unique_solution_of_brackets_span_lifts_iff_plane_cubic
    {τ : ℂ} {hτ : 0 < τ.im} (span : BracketsSpan τ) (lift : LiftsIff τ hτ)
    (cubic : PlaneCubic τ hτ) : ∃! w, Solves τ hτ w := by
  obtain ⟨v, h₁v, _, hLv⟩ := cubic
  have hv : Solves τ hτ v := ⟨h₁v, (lift v).mp hLv⟩
  exact ⟨v, hv, fun _ hw ↦ solves_eq_of_brackets_span span hw hv⟩

/-- The recursively built walls agree with any solution of the same next-row problem and
height-one normalization. -/
theorem build_eq_of_solves {τ : ℂ} {hτ : 0 < τ.im} (span : BracketsSpan τ)
    {v : Walls} (hv : Solves τ hτ v) : build τ hτ = v := by
  funext m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 =>
      funext i
      exact Fin.elim0 i
    | 1 => simpa only [build] using hv.1.symm
    | n+2 =>
      let prev : Walls := fun j ↦ if j < n+2 then build τ hτ j else 0
      have hprefix : ∀ j < n+2, prev j = v j := by
        intro j hj
        simpa [prev, hj] using ih j hj
      have hm : 2 ≤ n+2 := by omega
      have hn : IsNextRow τ hτ prev (n+2) (v (n+2)) := (isNextRow_congr hprefix).mpr (hv.2 _ hm)
      rw [build]
      change Classical.epsilon (IsNextRow τ hτ prev (n+2)) = v (n+2)
      exact IsNextRow.eq_of_bracketsSpan span hm (Classical.epsilon_spec ⟨_, hn⟩) hn

theorem reconstruction_of_brackets_span_lifts_iff_plane_cubic
    {τ : ℂ} {hτ : 0 < τ.im} (span : BracketsSpan τ) (lift : LiftsIff τ hτ)
    (cubic : PlaneCubic τ hτ) :
    Solves τ hτ (walls τ) ∧ Lifts τ (walls τ) ∧ Nonempty (PlaneModel τ hτ (walls τ)) := by
  obtain ⟨v, h₁v, hPv, hLv⟩ := cubic
  have hv : Solves τ hτ v := ⟨h₁v, (lift v).mp hLv⟩
  have hw : walls τ = v := by
    simpa only [walls, dite_eq_left hτ] using build_eq_of_solves span hv
  rw [hw]
  exact ⟨hv, hLv, hPv⟩

end DegreeNine
