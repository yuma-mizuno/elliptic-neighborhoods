module

public import FormalNeighborhoods.Polar.FirstWall
public import FormalNeighborhoods.Theta.Bracket.Quotient
public import FormalNeighborhoods.Formal.Wall.Splitting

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

theorem wallValue_sameRow {h k : Walls d} {m : ℕ} (hm : h m = k m) :
    wallValue h m = wallValue k m := by
  simp only [wallValue, hm]

theorem wallValue_sub (h k : Walls d) (m : ℕ) :
    wallValue (h-k) m = wallValue h m - wallValue k m := by
  simp only [wallValue, Pi.sub_apply, sub_div, sub_smul, Finset.sum_sub_distrib]

theorem wallValue_row_injective {h k : Walls d} {m : ℕ} (hm : 0 < m)
    (he : wallValue h m = wallValue k m) : h m = k m := by
  funext i
  have hh : wallValue (d := d) (Pi.single m (h m)) m = wallValue h m :=
    wallValue_sameRow (m := m) (by simp)
  have hk : wallValue (d := d) (Pi.single m (k m)) m = wallValue k m :=
    wallValue_sameRow (m := m) (by simp)
  rw [← hh, ← hk] at he
  have e := LinearMap.congr_fun he (TauCeti.thetaSectionsBasis (Nat.mul_pos d.hn hm) d.hτ 0 0 i)
  rw [wallValue_single hm, wallValue_single hm] at e
  exact (div_left_inj₀ (show wallGaussian d m i ≠ 0 from Complex.exp_ne_zero _)).mp e

/-- Two liftable wall sequences with the same evaluations on the quotient representatives agree. -/
theorem liftsAll_wallValue_injective
    {h k : Walls d} {μ ν : ℝ} (hh : LiftsAll h μ) (hk : LiftsAll k ν)
    (he : ∀ i : ParameterIndex d,
      wallValue h (i.1.val+1) (quotientRepresentatives d i) =
        wallValue k (i.1.val+1) (quotientRepresentatives d i)) :
    h = k := by
  funext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : 0 < m
    · obtain ⟨ξ, hξ⟩ := first_wall_difference hm (fun j _ _ ↦ hh j) (fun j _ _ ↦ hk j)
        (fun j hj ↦ ih j hj)
      have hξ₀ : ξ = 0 := by
        by_cases hm' : m ≤ 6
        · obtain ⟨j,rfl⟩ : ∃ j : Fin 6, j.val+1 = m := ⟨⟨m-1, by omega⟩, by dsimp; omega⟩
          apply (wallQuotientBasis d (j.val+1) hm).ext
          intro i
          have hB := LinearMap.congr_fun hξ (quotientRepresentatives d ⟨j,i⟩)
          rw [LinearMap.comp_apply, quotientRepresentatives_mkQ, wallValue_sub, LinearMap.sub_apply,
            he ⟨j,i⟩, sub_self] at hB
          exact hB.symm
        · have hzero : Module.finrank ℂ (PoissonQuotient d m) = 0 :=
            finrank_poissonQuotient_eq_zero_after_small_heights d (by have := d.hn; omega)
          have : FiniteDimensional ℂ (ThetaPiece d m) :=
            Module.Finite.of_basis (TauCeti.thetaSectionsBasis (Nat.mul_pos d.hn hm) d.hτ 0 0)
          have hSub : Subsingleton (PoissonQuotient d m) := Module.finrank_zero_iff.mp hzero
          apply LinearMap.ext
          intro f
          rw [Subsingleton.elim f 0, map_zero, map_zero]
      rw [hξ₀, LinearMap.zero_comp, wallValue_sub, sub_eq_zero] at hξ
      exact wallValue_row_injective hm hξ
    · have h0 : m = 0 := by omega
      subst m
      funext i
      exact (by have hi := i.isLt; simp at hi : False).elim

end FormalNeighborhoods
