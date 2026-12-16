module

public import FormalNeighborhoods.Naturality.Rigidity

/-! The harmonic coordinate criterion without any liftability hypothesis. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d d' : Data} {h : Walls d} {h' : Walls d'} {μ ν : ℝ} {m : ℕ}

open CategoryTheory TauCeti
variable {Y Y' : ℕ ⥤ ComplexAnalyticSpace.{0}}
    {P : Cylinder d Y} {Q : Cylinder d' Y'}
    {s : HarmonicChart h μ} {t : HarmonicChart h' ν}
    {L : formalPlane ⟶ formalPlane} {A : Marking d d'}


theorem ExtendsIn.harmonic (hw : IsWallAction h μ P.G) (hw' : IsWallAction h' ν Q.G)
    (s : HarmonicChart h μ) (t : HarmonicChart h' ν)
    {F : Y ≅ Y'} {Z V : Series} (e : ExtendsIn P.p Q.p A.α A.t A.r F Z V) :
    thetaPotential s.c = A.potential (thetaPotential t.c) ∧
      pull s.Z s.T Z = A.transport t.Z ∧ pull s.Z s.T V = A.transport t.T := by
  obtain ⟨L,hL,hz,hv,ep⟩ := e
  obtain ⟨ez,ev,h₀⟩ := hL.regular
  let u : MarkedSolution t A := {
    c := s.c
    Z := pull s.Z s.T Z
    V := pull s.Z s.T V
    ez := s.smooth_pull ez
    ev := s.smooth_pull ev
    z₀ := by funext z; rw [coeff_zero_pull,s.base,hz]; rfl
    v₀ := by funext z; rw [coeff_zero_pull,h₀]; rfl
    v₁ := by
      funext z
      rw [coeff_pull_of_vanish (congrFun s.normal_zero z) 1
        (fun j hj ↦ by rw [Nat.lt_one_iff.mp hj,h₀]),s.base,hv,s.normal_one,Pi.one_apply,pow_one,mul_one]
    kz := s.kernel_pull ez
    kv := s.kernel_pull ev
    deck := fun l W T eK ↦ lifted_equations (s := s) (t := t) (A := A) hw hw' hL hz ep l eK }
  obtain ⟨c',hc'⟩ := ThetaPullback.exists_transport A t.c
  let v : MarkedSolution t A := {
    c := c'
    Z := A.transport t.Z
    V := A.transport t.T
    ez := A.smooth_transport t.smoothZ
    ev := A.smooth_transport t.smoothT
    z₀ := by funext z; rw [A.coeff_transport,pow_zero,one_mul,t.base]
    v₀ := by funext z; rw [A.coeff_transport,t.normal_zero,Pi.zero_apply,mul_zero]; rfl
    v₁ := by funext z; rw [A.coeff_transport,t.normal_one,Pi.one_apply,pow_one,mul_one]
    kz := by rw [hc']; exact A.kernel_transport t.smoothZ t.kernelZ
    kv := by rw [hc']; exact A.kernel_transport t.smoothT t.kernelT
    deck := fun l W T eK ↦ transported_equations A l eK }
  refine ⟨Eq.trans ?_ hc',?_,?_⟩
  · exact PowerSeries.ext fun j ↦ (u.agree v j).1 j (by omega)
  · exact PowerSeries.ext fun j ↦ (u.agree v j).2.1 j (by omega)
  · exact PowerSeries.ext fun j ↦ (u.agree v j).2.2 j (by omega)

theorem ExtendsMarking.realizes (hw : IsWallAction h μ P.G) (hw' : IsWallAction h' ν Q.G)
    (s : HarmonicChart h μ) (t : HarmonicChart h' ν)
    {F : Y ≅ Y'} (e : ExtendsMarking P.p Q.p A.α A.t A.r F) :
    ∃ L, Realizes s t L A.transport ∧ P.p ≫ F.hom = L ≫ Q.p := by
  obtain ⟨Z,V,e⟩ := e
  have he := (ExtendsIn.harmonic (A := A) hw hw' s t e).2
  obtain ⟨L,hL,_,_,ep⟩ := e
  exact ⟨L.hom,Realizes.linear hL he.1 he.2,ep⟩

/-- An extension of the marking is unique when it exists, and exists exactly when the wall
functionals of the harmonic charts are compatible in every positive height. -/
theorem extension_iff (hw : IsWallAction h μ P.G) (hw' : IsWallAction h' ν Q.G)
    (s : HarmonicChart h μ) (t : HarmonicChart h' ν) (R : ThetaPullback A) :
    let extendsMap := ExtendsMarking P.p Q.p A.α A.t A.r
    (∀ F F', extendsMap F → extendsMap F' → F = F') ∧
    ((∃ F, extendsMap F) ↔ ∀ m > 0, CompatibleAt R s.c t.c m) := by
  refine ⟨?_,?_⟩
  · intro F G hF hG
    obtain ⟨L,hL,ep⟩ := ExtendsMarking.realizes (A := A) hw hw' s t hF
    obtain ⟨K,hK,eq⟩ := ExtendsMarking.realizes (A := A) hw hw' s t hG
    exact Iso.ext (P.cancel (ep.trans ((congrArg (· ≫ Q.p) (hL.unique hK)).trans eq.symm)))
  rw [R.all_compatible]
  constructor
  · rintro ⟨F,Z,V,e⟩
    exact (ExtendsIn.harmonic (A := A) hw hw' s t e).1
  · exact exists_extension hw hw'

end FormalNeighborhoods
