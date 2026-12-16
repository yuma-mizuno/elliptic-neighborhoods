module

public import FormalNeighborhoods.Harmonic.Coordinates
public import FormalNeighborhoods.Theta.LiftableWalls

/-! Rigidity of liftable walls in degree at least five and the harmonic completion. -/

public section

namespace FormalNeighborhoods

open scoped ComplexConjugate

/-- In degree at least five the first row determines every liftable wall. -/
theorem liftable_rigidity {d : Data} (hn : 5 ≤ d.n) {h k : Walls d} {μ ν : ℝ}
    (hh : LiftsAll h μ) (hk : LiftsAll k ν) (he : h 1 = k 1) : h = k := by
  funext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega with rfl | rfl | hm
    · funext i
      exact Fin.elim0 (Fin.cast (Nat.mul_zero d.n) i)
    · exact he
    · have hp : 0 < m := by omega
      obtain ⟨ξ, hξ⟩ := first_wall_difference hp (fun j _ _ ↦ hh j) (fun j _ _ ↦ hk j) ih
      have : Subsingleton (PoissonQuotient d m) :=
        Submodule.Quotient.subsingleton_iff.mpr (thetaBracketSpan_eq_top_of_five_le d hn hm)
      have hzero : ξ = 0 := by
        apply LinearMap.ext
        intro f
        rw [Subsingleton.elim f 0, map_zero, map_zero]
      rw [hzero, LinearMap.zero_comp, wallValue_sub, sub_eq_zero] at hξ
      exact wallValue_row_injective hp hξ

/-- At any cut, harmonic charts exist and recover the same unique completion at the conjugate
period. -/
theorem harmonic_completion {d : Data} (h : Walls d) (μ : ℝ) :
    ∃ H : ℂ → Walls d, (∀ K, IsCompletion h K ↔ K = H) ∧
      Nonempty (HarmonicChart h μ) ∧ ∀ s : HarmonicChart h μ, s.c = H (conj d.τ) := by
  obtain ⟨s, _⟩ := exists_harmonicChart h μ
  have hH := completion_spec h
  refine ⟨completion h, ?_, ⟨s⟩, harmonicCoordinates_eq_completion⟩
  intro K
  exact ⟨fun hK ↦ hK.unique hH, fun e ↦ e.symm ▸ hH⟩

end FormalNeighborhoods
