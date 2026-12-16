module

public import FormalNeighborhoods.Analytic.Lift
public import FormalNeighborhoods.Analytic.Descent

/-! Any marked analytic isomorphism intertwines the deck transformations
having the same action on the reduced axis. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries CategoryTheory TauCeti
open scoped Manifold ContDiff
variable {d : Data} {Y Y' : ℕ ⥤ ComplexAnalyticSpace.{0}}


variable {d' : Data}

/-- A map over the quotients intertwines the deck lifts when their composites agree on the reduced
axis. -/
theorem Cylinder.intertwine (P : Cylinder d Y) (Q : Cylinder d' Y')
    {L : formalPlane ⟶ formalPlane} {F : Y ⟶ Y'} (ep : P.p ≫ F = L ≫ Q.p)
    {Z V : Series} (hl : HasCoordinates L Z V)
    {u v : formalPlane ⟶ formalPlane} {Z₁ V₁ Z₂ V₂ : Series}
    (hu : HasCoordinates u Z₁ V₁) (hv : HasCoordinates v Z₂ V₂)
    (hu' : u ≫ P.p = P.p) (hv' : v ≫ Q.p = Q.p)
    (eb : ∀ z, coeff 0 Z (coeff 0 Z₁ z) = coeff 0 Z₂ (coeff 0 Z z)) :
    Series.pull Z₁ V₁ Z = Series.pull Z V Z₂ ∧ Series.pull Z₁ V₁ V = Series.pull Z V V₂ := by
  have e : u ≫ L = L ≫ v := by
    refine Q.lift_unique ?_ (by rw [Category.assoc, ← ep, ← Category.assoc, hu',
      Category.assoc L v, hv', ep])
    intro m x
    change ((L.app m).hom.left.base ((u.app m).hom.left.base x)).down.val.1 =
      ((v.app m).hom.left.base ((L.app m).hom.left.base x)).down.val.1
    rw [hl.base_apply, hv.base_apply, hu.base_apply, hl.base_apply, eb]
  obtain ⟨ez,ev,hv₀⟩ := hl.regular
  obtain ⟨eu,eu',eu₀⟩ := hu.regular
  obtain ⟨ew,ew',ew₀⟩ := hv.regular
  have h := hu.comp hl eu eu' eu₀ ez ev hv₀
  rw [e] at h
  exact h.injective (hl.comp hv ez ev hv₀ ew ew' ew₀)

/-- A coordinate lift inducing the identity on the axis is periodic in its coordinate increments and
intertwines the second deck charts. -/
theorem Cylinder.intertwine_standard (P : Cylinder d Y) (Q : Cylinder d Y')
    {L : formalPlane ⟶ formalPlane} {F : Y ⟶ Y'} (ep : P.p ≫ F = L ≫ Q.p)
    {B : ChartMap} (hl : HasCoordinates L B.Z (X * B.R)) (hz : coeff 0 B.Z = id)
    (er : Entire B.R) :
    PeriodicSeries (B.Z - Series.base) ∧ PeriodicSeries B.R ∧
      P.G.compose B = B.compose Q.G := by
  have ha := P.intertwine Q ep hl P.first Q.first P.invariant.1 Q.invariant.1
    (by intro z; rw [hz]; rfl)
  have hb := P.intertwine Q ep hl P.second Q.second P.invariant.2 Q.invariant.2
    (by intro z; rw [hz, P.leading.1, Q.leading.1]; rfl)
  have e1 : Entire 1 := by
    intro i z
    rw [coeff_one]
    split <;> exact analyticAt_const
  change _ = B.act (Series.base + 1) ∧ _ = B.act X at ha
  rw [B.act_add Entire.base e1, B.act_base, B.act_one, B.act_transverse] at ha
  refine ⟨?_,?_,ChartMap.ext_coords hb.1 ?_⟩
  · intro i z
    have e := first_pull B.Z i z
    have eb := first_pull Series.base i z
    rw [ha.1,map_add,Pi.add_apply] at e
    rw [Series.pull_base_eq,map_add,Pi.add_apply] at eb
    simp only [map_sub,Pi.sub_apply]
    linear_combination eb - e
  · intro i z
    have e := first_pull (X * B.R) (i+1) z
    rw [ha.2,coeff_succ_X_mul] at e
    exact e.symm
  · have e : P.G.act (X * B.R) = B.act (X * Q.G.R) := hb.2
    rw [P.G.act_mul Entire.X er, B.act_mul Entire.X Q.regular.2.1, P.G.act_transverse,
      B.act_transverse, mul_assoc, mul_assoc] at e
    apply PowerSeries.ext
    intro j
    simpa only [coeff_succ_X_mul, ChartMap.compose] using congrArg (coeff (j+1)) e

end FormalNeighborhoods
