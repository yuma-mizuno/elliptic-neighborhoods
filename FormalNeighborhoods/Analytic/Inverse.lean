module

public import FormalNeighborhoods.Analytic.Composition
public import FormalNeighborhoods.Formal.LocalInverse

/-! A coordinate change over the identity is invertible when its first
normal coefficient does not vanish. -/

public section
noncomputable section
namespace FormalNeighborhoods.Analytic
open PowerSeries Filter TauCeti
open scoped Topology Manifold ContDiff
variable {m n : ℕ} {F Z V : Series}
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.holomorphicStructureSheaf TauCeti.closedAnalyticSubspace

open Series

theorem hol_univ_iff : hol Set.univ F ↔ Entire F := by
  constructor
  · intro h j z
    exact (h j).analyticAt (by simp)
  · intro h j z _
    exact (h j z).differentiableAt.differentiableWithinAt

private theorem right_inverse {f : formalPlane ⟶ formalPlane} (hf : HasCoordinates f Z V)
    (ez : Entire Z) (ev : Entire V) (hz : coeff 0 Z = id) (hv : coeff 0 V = 0)
    (hu : ∀ z, coeff 1 V z ≠ 0) :
    ∃ (g : formalPlane ⟶ formalPlane) (W T : Series),
      HasCoordinates g W T ∧ Entire W ∧ Entire T ∧ coeff 0 W = id ∧ coeff 0 T = 0 ∧
        (∀ z, coeff 1 T z ≠ 0) ∧ f ≫ g = 𝟙 _ := by
  have inv (G : Series) (eg : Entire G) : ∃ U, Entire U ∧ pull Z V U = G := by
    obtain ⟨U,eu,e⟩ := exists_hol_pull_eq isOpen_univ (hol_univ_iff.mpr ez)
      (hol_univ_iff.mpr ev) (hol_univ_iff.mpr eg) (fun z _ ↦ congrFun hz z)
      (fun z _ ↦ congrFun hv z) (fun z _ ↦ hu z)
    refine ⟨U,hol_univ_iff.mp eu,?_⟩
    ext j z
    exact e z trivial j
  obtain ⟨W,ew,hW⟩ := inv Series.base Entire.base
  obtain ⟨T,et,hT⟩ := inv X Entire.X
  have h₀ (G : Series) : coeff 0 (pull Z V G) = coeff 0 G := by
    funext z
    rw [coeff_zero_pull,hz]
    rfl
  have ht : coeff 0 T = 0 := by rw [← h₀ T,hT,coeff_zero_X]
  have hg := axisMorphism_hasCoordinates ew et ht
  refine ⟨_,W,T,hg,ew,et,?_,ht,?_,?_⟩
  · rw [← h₀ W,hW, Series.base,coeff_zero_C]
  · intro z
    have e := coeff_pull_of_vanish (Z := Z) (V := V) (F := T) (z := z) (congrFun hv z) 1
      (fun j hj ↦ by rw [Nat.lt_one_iff.mp hj, ht])
    rw [hT, coeff_one_X, Pi.one_apply, hz, id_eq] at e
    intro ht'
    rw [ht', zero_mul] at e
    exact one_ne_zero e
  · have hcomp := hf.comp hg ez ev hv ew et ht
    rw [hW,hT] at hcomp
    exact hcomp.unique HasCoordinates.identity

/-- A formal change of coordinates fixing the boundary and having a nowhere-zero leading normal
factor gives an isomorphism of the thickening tower. -/
theorem exists_axisIso (ez : Entire Z) (ev : Entire V) (hz : coeff 0 Z = id)
    (hv : coeff 0 V = 0) (hu : ∀ z, coeff 1 V z ≠ 0) :
    ∃ L : formalPlane ≅ formalPlane, HasCoordinates L.hom Z V := by
  let f := axisMorphism ez ev hv
  have hf : HasCoordinates f Z V := axisMorphism_hasCoordinates ez ev hv
  obtain ⟨g,W,T,hg,ew,et,hw,ht,h₁,e⟩ := right_inverse hf ez ev hz hv hu
  obtain ⟨k,_,_,_,_,_,_,_,_,e'⟩ := right_inverse hg ew et hw ht h₁
  have eq : f = k := by rw [← Category.id_comp k, ← e, Category.assoc, e', Category.comp_id]
  exact ⟨⟨f,g,e,by rw [eq,e']⟩,hf⟩

end FormalNeighborhoods.Analytic

namespace FormalNeighborhoods
open CategoryTheory PowerSeries

/-- A boundary-fixing chart with nowhere-vanishing leading multiplier induces
an automorphism of the entire tower of thickenings. -/
theorem ChartMap.exists_axisIso {B : ChartMap} (ez : Entire B.Z) (er : Entire B.R)
    (hz : coeff 0 B.Z = id) (hc : ∀ z, coeff 0 B.R z ≠ 0) :
    ∃ L : formalPlane ≅ formalPlane, HasCoordinates L.hom B.Z (X * B.R) := by
  apply Analytic.exists_axisIso ez (Entire.X.mul er) hz (coeff_zero_X_mul _)
  intro z
  rw [show 1 = 0+1 from rfl, coeff_succ_X_mul]
  exact hc z

end FormalNeighborhoods
