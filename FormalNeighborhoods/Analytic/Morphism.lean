module

public import FormalNeighborhoods.Analytic.Congruence

/-! A holomorphic pair with zero transverse constant term defines a morphism
of the tower. Naturality is checked on the actual analytic subspaces. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Analytic
open PowerSeries Filter TauCeti
open scoped Topology Manifold ContDiff
variable {m n : ℕ} {F Z V : Series}
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.holomorphicStructureSheaf TauCeti.closedAnalyticSubspace


/-- The ambient polynomial map obtained by evaluating both coordinate series through transverse
degree `m`. -/
def planeMap (m : ℕ) (Z V : Series) (p : Plane) : Plane :=
  (polynomialAt m Z p, polynomialAt m V p)

theorem planeMap_md (m : ℕ) (hZ : Entire Z) (hV : Entire V) :
    ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω (planeMap m Z V) := by
  apply contMDiff_iff_contDiff.mpr
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact ((analytic_polynomialAt m hZ p).prod (analytic_polynomialAt m hV p)).contDiffAt

theorem planeMap_le (m : ℕ) (hZ : Entire Z) (hV : Entire V) (v₀ : coeff 0 V = 0) :
    (axisIdeal m).map (precompTop 𝓘(ℂ, Plane) Plane (planeMap m Z V) (planeMap_md m hZ hV)) ≤
      axisIdeal m := by
  rw [axisIdeal, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton,
    map_pow]
  apply pow_dvd_pow_of_dvd
  let G := fun p : Plane ↦ ∑ i ∈ Finset.range m, coeff (i+1) V p.1 * p.2 ^ i
  have hG : AnalyticOnNhd ℂ G (↑(⊤ : TopologicalSpace.Opens Plane)) := by
    intro x _
    unfold G
    exact Finset.analyticAt_fun_sum _ fun i _ ↦ ((hV (i+1) _).comp analyticAt_fst).mul
      (analyticAt_snd.pow i)
  refine ⟨ofAnalyticOnNhd (U := ⊤) G hG, ?_⟩
  apply holomorphicStructureSheaf.ext
  intro x
  erw [precompTop_apply, holomorphicStructureSheaf.mul_apply, ofAnalyticOnNhd_apply,
    ofAnalyticOnNhd_apply, ofAnalyticOnNhd_apply]
  change polynomialAt m V x.val = x.val.2 * G x.val
  rw [polynomialAt, Finset.sum_range_succ', v₀, Pi.zero_apply, zero_mul, add_zero]
  unfold G
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring

/-- The endomorphism of the `m`th thickening induced by the truncated coordinate change. -/
def axisMap (m : ℕ) (hZ : Entire Z) (hV : Entire V) (v₀ : coeff 0 V = 0) :
    formalPlane.obj m ⟶ formalPlane.obj m :=
  ObjectProperty.homMk (mapOver (planeMap_md m hZ hV) (planeMap_le m hZ hV v₀))

theorem axisMap_natural (hZ : Entire Z) (hV : Entire V) (v₀ : coeff 0 V = 0) (m : ℕ) :
    formalPlane.map (homOfLE (Nat.le_succ m)) ≫ axisMap (m+1) hZ hV v₀ =
      axisMap m hZ hV v₀ ≫ formalPlane.map (homOfLE (Nat.le_succ m)) := by
  let hle : axisIdeal (m+1) ≤ axisIdeal m :=
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (Nat.le_succ (m+1)))
  apply ObjectProperty.hom_ext
  have hi : (formalPlane.map (homOfLE (Nat.le_succ m))).hom = inclusion hle := by
    unfold formalPlane
    rw [Functor.ofSequence_map_homOfLE_succ]
    rfl
  change (formalPlane.map _).hom ≫ (axisMap _ hZ hV v₀).hom =
    (axisMap _ hZ hV v₀).hom ≫ (formalPlane.map _).hom
  rw [hi]
  apply Over.OverMorphism.ext
  change (inclusion.{0} hle ≫ mapOver (planeMap_md (m+1) hZ hV) (planeMap_le (m+1) hZ hV v₀)).left =
    (mapOver (planeMap_md m hZ hV) (planeMap_le m hZ hV v₀) ≫ inclusion hle).left
  erw [Over.comp_left, Over.comp_left, inclusion_left, mapOver_left, mapOver_left,
    ← LocallyRingedSpace.uliftMap_comp, ← LocallyRingedSpace.uliftMap_comp]
  apply congrArg LocallyRingedSpace.uliftMap
  apply (cancel_mono (ι (axisIdeal (m+1)))).mp
  conv_lhs => rw [Category.assoc, map_comp_ι, ← Category.assoc, map_comp_ι]
  conv_rhs => rw [Category.assoc, map_comp_ι, ← Category.assoc, map_comp_ι]
  simp only [locallyRingedSpaceHom_id, Category.comp_id]
  have e (F : Series) (z : ℂ) : JetEq (m+1) (jetAt (polynomialAt (m+1) F) z)
      (jetAt (polynomialAt m F) z) :=
    ((polynomialAt_represents (m+1) F z).mono (by omega)).trans (polynomialAt_represents m F z).symm
  exact ambient_congr (planeMap_md (m+1) hZ hV) (planeMap_md m hZ hV) (e Z) (e V)

/-- The endomorphism of the thickening tower induced by entire coordinate series whose transverse
coordinate vanishes on the axis. -/
def axisMorphism (hZ : Entire Z) (hV : Entire V) (v₀ : coeff 0 V = 0) :
    formalPlane ⟶ formalPlane :=
  NatTrans.ofSequence (fun m ↦ axisMap m hZ hV v₀) (axisMap_natural hZ hV v₀)

/-- The analytic tower morphism induced by a pair of series has that pair as its coordinates. -/
theorem axisMorphism_hasCoordinates (hZ : Entire Z) (hV : Entire V) (v₀ : coeff 0 V = 0) :
    HasCoordinates (axisMorphism hZ hV v₀) Z V :=
  fun m ↦ ⟨planeMap_md m hZ hV, planeMap_le m hZ hV v₀, rfl⟩

end FormalNeighborhoods.Analytic
