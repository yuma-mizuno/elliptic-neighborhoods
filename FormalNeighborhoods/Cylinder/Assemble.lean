module

public import FormalNeighborhoods.Cylinder.Deck.Series

/-!
# Cylinder data from deck coordinates

The formal-plane cover, the lattice action, and coordinate series for maps with a prescribed
boundary translation yield a cylinder presentation of the neighborhood.
-/

public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
variable {X Y Z : LocallyRingedSpace.{0}} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
open TauCeti
open scoped Manifold ContDiff


variable {D E F : Diagram} {i j k : ℕ}
open LocallyRingedSpace holomorphicStructureSheaf Function.Periodic
variable {d : Data}


open PowerSeries FormalNeighborhoods.Quotient
variable {a b : formalPlane ≅ formalPlane}

/-- A smooth formal surface with elliptic boundary has a cylinder presentation when the required
deck maps admit the given coordinate series. -/
theorem cylinder_of_series (e : elliptic d ≅ D.obj 0) (hD : IsSmoothFormalSurface D)
    (series : ∀ (f : formalPlane ⟶ formalPlane) (s : ℂ),
      (∀ m x, axis m ((component f m).base x) = axis m x + s) →
      ∃ Z V : Series, Entire Z ∧ Entire V ∧ coeff 0 Z = (fun z ↦ z+s) ∧
        coeff 0 V = 0 ∧ HasCoordinates f Z V) :
    ∃ P : Cylinder d D, P.e = e := by
  obtain ⟨C⟩ := coordinates hD e
  let p := C.cover hD
  have h0 := C.cover_zero hD
  have hl := C.cover_local hD
  obtain ⟨_,Q,_⟩ := exists_wall_quotient (0 : Walls d) 0
  let a := Q.a
  have ha := shift_axis Q.first
  have ia : a.hom ≫ p = p := C.invariant hD Q.first
  obtain ⟨b,hb,ib⟩ := exists_deck hD e p h0 hl
  have hc : a.hom ≫ b.hom = b.hom ≫ a.hom :=
    deck_lattice_commute (d := d) p (fun m ↦ (hl m).2) ia ib (1,0) (0,1)
      (by intro m x; simpa [Data.shift,a] using ha m x) (by intro m x; simpa [Data.shift] using hb m x)
  obtain ⟨Z,V,ez,ev,hz,hv,h⟩ := series b.hom d.τ hb
  obtain ⟨W,T,_,_,_,_,hi⟩ := series b.inv _ (inverse_shift hb)
  let G : ChartMap := ⟨Z,Series.tail V⟩
  have er : Entire G.R := by
    intro i z
    change AnalyticAt ℂ (coeff i (Series.tail V)) z
    rw [Series.coeff_tail]
    exact ev _ _
  have hs : HasCoordinates b.hom G.Z (PowerSeries.X * G.R) := by
    change HasCoordinates b.hom Z (PowerSeries.X * Series.tail V)
    rwa [x_mul_tail_of_zero hv]
  have hn (z : ℂ) : coeff 0 G.R z ≠ 0 := by
    change coeff 0 (Series.tail V) z ≠ 0
    rw [Series.coeff_tail]
    exact normal_nonzero h hi z
  exact ⟨⟨e,p,a,b,G,Q.first,hs,⟨ez,er,deck_periodicity Q.first hs hc⟩,
    ⟨hz,hn⟩,hc,h0,hl,⟨ia,ib⟩,deck_descent hD e p a b ha hb hc h0 hl ⟨ia,ib⟩⟩,rfl⟩

end FormalNeighborhoods.CylinderCover
