module

public import FormalNeighborhoods.Theta.Bracket.Rigidity

/-!
# Wall functionals on the theta bracket quotient

A liftable wall is detected by its values on representatives of the Poisson quotient. Injectivity of these values gives coordinates for liftable wall families.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

variable {d : Data}

/-- A basis of the theta bracket quotient indexed by its dimension. -/
def wallQuotientBasis (d : Data) (m : ℕ) (hm : 0 < m) :
    Module.Basis (Fin (Module.finrank ℂ (PoissonQuotient d m))) ℂ (PoissonQuotient d m) := by
  have : FiniteDimensional ℂ (ThetaPiece d m) :=
    Module.Finite.of_basis (TauCeti.thetaSectionsBasis (Nat.mul_pos d.hn hm) d.hτ 0 0)
  exact Module.finBasis ℂ (PoissonQuotient d m)

/-- Choose representatives of a basis of each nontrivial positive-height Poisson quotient. -/
def quotientRepresentatives (d : Data) (i : ParameterIndex d) : ThetaPiece d (i.1.val+1) :=
  Classical.choose ((thetaBracketSpan d (i.1.val+1)).mkQ_surjective
    (wallQuotientBasis d (i.1.val+1) (Nat.zero_lt_succ _) i.2))

theorem quotientRepresentatives_mkQ (d : Data) (j : Fin 6)
    (i : Fin (Module.finrank ℂ (PoissonQuotient d (j.val+1)))) :
    (thetaBracketSpan d (j.val+1)).mkQ (quotientRepresentatives d ⟨j,i⟩) =
      wallQuotientBasis d (j.val+1) (Nat.zero_lt_succ _) i :=
  Classical.choose_spec ((thetaBracketSpan d (j.val+1)).mkQ_surjective
    (wallQuotientBasis d (j.val+1) (Nat.zero_lt_succ _) i))

/-- Equality on quotient representatives through height `M` determines the wall rows through
height `M` using only lifts in the lower heights. -/
theorem liftsThrough_wallValue_rows_eq {h k : Walls d} {μ ν : ℝ} {M : ℕ}
    (hh : LiftsThrough h μ (M-1)) (hk : LiftsThrough k ν (M-1))
    (he : ∀ i : ParameterIndex d, i.1.val+1 ≤ M →
      wallValue h (i.1.val+1) (quotientRepresentatives d i) =
        wallValue k (i.1.val+1) (quotientRepresentatives d i)) : ∀ m ≤ M, h m = k m := by
  apply hh.eq_rows_of_eq_on_quotients hk
  intro m hmM hm hQ lower
  have hm' : m ≤ 6 := by
    by_contra! hlarge
    have hzero := finrank_poissonQuotient_eq_zero_after_small_heights d (m := m)
      (by have := d.hn; omega)
    omega
  obtain ⟨j, rfl⟩ : ∃ j : Fin 6, j.val+1 = m := ⟨⟨m-1, by omega⟩, by dsimp; omega⟩
  have hle : j.val + 1 - 1 ≤ M - 1 := Nat.sub_le_sub_right hmM 1
  apply wall_row_eq_of_first_difference hm (fun a ha ham ↦ hh a ha (ham.trans hle))
    (fun a ha ham ↦ hk a ha (ham.trans hle)) lower
  intro ξ hξ
  apply (wallQuotientBasis d (j.val+1) hm).ext
  intro i
  have hB := LinearMap.congr_fun hξ (quotientRepresentatives d ⟨j,i⟩)
  rw [LinearMap.comp_apply, quotientRepresentatives_mkQ, wallValue_sub, LinearMap.sub_apply,
    he ⟨j,i⟩ hmM, sub_self] at hB
  exact hB.symm

/-- Two liftable wall sequences with the same evaluations on the quotient representatives agree. -/
theorem liftsAll_wallValue_injective
    {h k : Walls d} {μ ν : ℝ} (hh : LiftsAll h μ) (hk : LiftsAll k ν)
    (he : ∀ i : ParameterIndex d,
      wallValue h (i.1.val+1) (quotientRepresentatives d i) =
        wallValue k (i.1.val+1) (quotientRepresentatives d i)) :
    h = k := by
  funext m
  exact liftsThrough_wallValue_rows_eq (fun j _ _ ↦ hh j) (fun j _ _ ↦ hk j)
    (fun i _ ↦ he i) m le_rfl

end FormalNeighborhoods
