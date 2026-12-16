module

public import FormalNeighborhoods.Deformation.Inverse

/-!
# Polynomial families and their inverse criteria

The wall family and its inverse coordinate map are weighted polynomial. The equations characterize the unique liftable wall assigned to a parameter.
-/

public section
noncomputable section
namespace FormalNeighborhoods.Deformation
open MvPolynomial
variable {d : Data} {μ : ℝ} {m n : ℕ} {r k : ℕ}

/-- The coordinates given by theta bracket quotient representatives recover a polynomial liftable
wall family. -/
theorem WallFamily.polynomial (F : WallFamily d μ) :
    let I := ParameterIndex d
    let w : I → ℕ := fun i ↦ i.1.val + 1
    ∃ (s : (i : I) → ThetaPiece d (w i))
      (P : (m : ℕ) → Fin (d.n * m) → MvPolynomial I ℂ),
      (∀ j : Fin 6, ∃ B : Module.Basis (Fin (Module.finrank ℂ (PoissonQuotient d (j.val+1))))
          ℂ (PoissonQuotient d (j.val+1)),
        ∀ k, B k = (thetaBracketSpan d (j.val+1)).mkQ (s ⟨j,k⟩)) ∧
      (∀ m k, (P m k).IsWeightedHomogeneous w m) ∧
      ∀ (t : I → ℂ) (h : Walls d),
        (LiftsAll h μ ∧
          (∀ i, wallValue h (w i) (s i) = t i)) ↔
        (∀ m k, h m k = MvPolynomial.eval t (P m k))  := by
  let s := quotientRepresentatives d
  have h := F.param_weight
  unfold HasWeight at h
  choose P hP eP using h
  refine ⟨s,P,?_,hP,fun y h ↦ ?_⟩
  · intro j
    exact ⟨wallQuotientBasis d _ (Nat.succ_pos _),
      fun k ↦ (quotientRepresentatives_mkQ d j k).symm⟩
  · refine (F.image_iff h y).trans ?_
    constructor
    · rintro rfl
      exact fun m j ↦ eP m j y
    · intro he
      exact funext fun m ↦ funext fun j ↦ (he m j).trans (eP m j y).symm

/-- The deformation input yields weighted polynomials for the walls, their inverse parameter map,
and the corresponding equations. -/
theorem Input.classification {D : ThetaCone d r k} (H : Input μ D) :
    let I := ParameterIndex d
    let wt : I → ℕ := fun i ↦ i.1.val + 1
    let J := Σ m : ℕ, Fin (d.n * m)
    ∃ (P : I → Fin k → MvPolynomial (Fin r) ℂ)
      (A : (m : ℕ) → Fin (d.n * m) → MvPolynomial I ℂ)
      (B : I → MvPolynomial J ℂ),
      (∀ i j, (wt i ≤ D.e j ∧ IsWeightedHomogeneous D.w (P i j) (D.e j - wt i)) ∨ P i j = 0) ∧
      (∀ m l, IsWeightedHomogeneous wt (A m l) m) ∧
      (∀ i, IsWeightedHomogeneous (fun j : J ↦ j.1) (B i) (wt i)) ∧
      ∀ (t : I → ℂ) (h : Walls d),
        let G := weightedDeformationEquations wt D.R P t
        (Nonempty (PoleReesPresentation h μ D.w D.x G) ↔
          ∀ m l, h m l = MvPolynomial.eval t (A m l)) ∧
        (Nonempty (PoleReesPresentation h μ D.w D.x G) ↔
          LiftsAll h μ ∧ ∀ i, t i = MvPolynomial.eval (fun j : J ↦ h j.1 j.2) (B i))  := by
  let F := H.toWallFamily
  have h := F.wall_weight
  unfold HasWeight at h
  choose B hB eB using h
  refine ⟨H.P,H.A,B,H.shape,H.homogeneous,hB,fun t h ↦ ?_⟩
  constructor
  · exact (H.equiv t h).trans ⟨fun he m l ↦ congrFun (congrFun he m) l,
      fun he ↦ funext fun m ↦ funext (he m)⟩
  · refine (H.equiv t h).trans ((F.preimage_iff h t).trans (and_congr_right fun _ ↦ ?_))
    let x := fun j : WallIndex d ↦ h j.1 j.2
    exact ⟨fun ht i ↦ (congrFun ht i).trans (eB i x),
      fun hB' ↦ funext fun i ↦ (hB' i).trans (eB i x).symm⟩

end FormalNeighborhoods.Deformation
