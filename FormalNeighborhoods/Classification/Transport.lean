module

public import FormalNeighborhoods.Classification.Cancel
public import FormalNeighborhoods.Classification.Lift
public import FormalNeighborhoods.Classification.Marking
public import FormalNeighborhoods.Analytic.MarkedIso

/-! # The action of an analytic isomorphism on the marked normal line -/

public section
noncomputable section

namespace FormalNeighborhoods
open CategoryTheory PowerSeries TauCeti
open scoped Manifold ContDiff

variable {d : Data} {Y Y' : ℕ ⥤ ComplexAnalyticSpace.{0}}

private theorem firstJet {Z V : Series} (hz : coeff 0 Z = id) (hv : coeff 0 V = 0) :
    (fun p ↦ (polynomialAt 1 Z p, polynomialAt 1 V p)) =
    fun p : Plane ↦ (p.1 + coeff 1 Z p.1 * p.2, coeff 1 V p.1 * p.2) := by
  funext p
  simp only [polynomialAt, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one, mul_one, hz, hv, id_eq, Pi.zero_apply]

private theorem entireConstant {a : ℂ → ℂ} (ha : ∀ z, AnalyticAt ℂ a z) :
    Entire (C a) := by
  rintro (_|m) z
  · rw [coeff_zero_C]
    exact ha z
  · rw [coeff_C_of_ne_zero (Nat.succ_ne_zero m)]
    exact analyticAt_const

theorem Cylinder.normalJet_iff (P : Cylinder d Y) (c : ℂ → ℂ)
    (j : formalPlane.obj 1 ⟶ Y.obj 1) (r : ℂ → ℂ) :
    P.normalJet c j r ↔ ∃ (g : formalPlane ⟶ formalPlane) (Z V : Series),
      HasCoordinates g Z V ∧ coeff 0 Z = id ∧ c * coeff 1 V = r ∧
        j = g.app 1 ≫ P.p.app 1 := by
  constructor
  · rintro ⟨a,b,ha,hb,hr,hj⟩
    let Z := Series.base + (X : Series) * C a
    let V := (X : Series) * C b
    have hZ : coeff 0 Z = id := by simp [Z, Series.base]
    have hV : coeff 0 V = 0 := coeff_zero_X_mul _
    have hz : coeff 1 Z = a := by
      rw [show 1 = 0+1 from rfl, map_add, coeff_succ_X_mul, coeff_zero_C]
      simp [Series.base]
    have hv : coeff 1 V = b := by rw [show 1 = 0+1 from rfl, coeff_succ_X_mul, coeff_zero_C]
    have eq := firstJet hZ hV
    rw [hz,hv] at eq
    rw [← eq] at hj
    obtain ⟨hf,he,e⟩ := hj
    have eZ := Entire.base.add (Entire.X.mul (entireConstant ha))
    have eV := Entire.X.mul (entireConstant hb)
    refine ⟨_,Z,V,Analytic.axisMorphism_hasCoordinates eZ eV hV,hZ,by rw [hv,hr],?_⟩
    apply ObjectProperty.hom_ext
    exact e
  · rintro ⟨g,Z,V,hg,hz,hr,rfl⟩
    obtain ⟨hf,he,eq⟩ := hg 1
    refine ⟨_,_,hg.regular.1 1,hg.regular.2.1 1,hr,?_⟩
    rw [← firstJet hz hg.regular.2.2]
    exact ⟨hf,he,congrArg (· ≫ (P.p.app 1).hom) eq⟩

private theorem normal_comp {g l : formalPlane ⟶ formalPlane} {Z V W T : Series}
    (hg : HasCoordinates g Z V) (hl : HasCoordinates l W T)
    (hz : coeff 0 Z = id) (hw : coeff 0 W = id) :
    ∃ U S, HasCoordinates (g ≫ l) U S ∧ coeff 0 U = id ∧
      coeff 1 S = coeff 1 T * coeff 1 V := by
  obtain ⟨eZ,eV,hV⟩ := hg.regular
  obtain ⟨eW,eT,hT⟩ := hl.regular
  refine ⟨_,_,hg.comp hl eZ eV hV eW eT hT,?_,?_⟩
  · funext z
    rw [Series.coeff_zero_pull, hz, hw]
    rfl
  · funext z
    rw [Series.coeff_pull_of_vanish (congrFun hV z) 1 (fun j hj ↦ by
      rw [Nat.lt_one_iff.mp hj,hT]), hz, pow_one]
    rfl

variable {P : Cylinder d Y} {Q : Cylinder d Y'} {f : Y ≅ Y'}
    {L : formalPlane ≅ formalPlane} {Z V : Series} {c c' : ℂ → ℂ}

private theorem normal_forward (hl : HasCoordinates L.hom Z V) (hz : coeff 0 Z = id)
    (ep : P.p ≫ f.hom = L.hom ≫ Q.p) (hc : c' * coeff 1 V = c)
    {j : formalPlane.obj 1 ⟶ Y.obj 1} {r : ℂ → ℂ} (hj : P.normalJet c j r) :
    Q.normalJet c' (j ≫ f.hom.app 1) r := by
  obtain ⟨g,W,T,hg,hw,hr,rfl⟩ := (P.normalJet_iff _ _ _).mp hj
  obtain ⟨U,S,h,hu,hs⟩ := normal_comp hg hl hw hz
  refine (Q.normalJet_iff _ _ _).mpr ⟨_,U,S,h,hu,?_,?_⟩
  · rw [hs, ← mul_assoc, hc, hr]
  · change (g.app 1 ≫ P.p.app 1) ≫ f.hom.app 1 = (g.app 1 ≫ L.hom.app 1) ≫ Q.p.app 1
    rw [Category.assoc, Category.assoc]
    exact congrArg (g.app 1 ≫ ·) (NatTrans.congr_app ep 1)

/-- The first-order test is equivalent to the usual change-of-frame formula
for the transverse derivative of a lift. -/
theorem Cylinder.normalJet_transport (hl : HasCoordinates L.hom Z V) (hz : coeff 0 Z = id)
    (ep : P.p ≫ f.hom = L.hom ≫ Q.p) :
    (∀ j r, P.normalJet c j r ↔ Q.normalJet c' (j ≫ f.hom.app 1) r) ↔
      c' * coeff 1 V = c := by
  constructor
  · intro hn
    have hj : P.normalJet c (P.p.app 1) c := (P.normalJet_iff _ _ _).mpr
      ⟨_,_,_,HasCoordinates.identity,by simp [Series.base],by simp,by simp⟩
    obtain ⟨g,W,T,hg,hw,hr,e⟩ := (Q.normalJet_iff _ _ _).mp ((hn _ _).mp hj)
    rw [Q.coeff_one_eq hl hg hz hw ((NatTrans.congr_app ep 1).symm.trans e), hr]
  intro hc j r
  refine ⟨normal_forward hl hz ep hc, fun hj ↦ ?_⟩
  have eb (x : (formalPlane.obj 0).obj.left) : (L.symm.hom.app 0).hom.left.base x = x := by
    have h (x : (formalPlane.obj 0).obj.left) : (L.hom.app 0).hom.left.base x = x := by
      apply (Quotient.axis 0).injective
      exact (hl.base_apply 0 x).trans (congrFun hz _)
    have e := congrArg (fun u : formalPlane ⟶ formalPlane ↦ (u.app 0).hom.left.base x)
      L.inv_hom_id
    exact (h _).symm.trans e
  obtain ⟨W,T,hk,hw⟩ := exists_coordinates_of_boundary L.symm eb
  obtain ⟨U,S,h,_,hs⟩ := normal_comp hk hl hw hz
  rw [Iso.symm_hom, L.inv_hom_id] at h
  have ht : c * coeff 1 T = c' := by
    rw [← hc, mul_assoc, ← hs, (h.injective HasCoordinates.identity).2, coeff_one_X, mul_one]
  have ei : Q.p ≫ f.symm.hom = L.symm.hom ≫ P.p := by
    apply (cancel_mono f.hom).mp
    simp [ep]
  have h' := normal_forward hk hw ei ht hj
  simpa using h'

end FormalNeighborhoods
