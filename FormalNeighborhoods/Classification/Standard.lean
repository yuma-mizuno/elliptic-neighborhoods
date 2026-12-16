module

public import FormalNeighborhoods.Classification.Transport
public import FormalNeighborhoods.Quotient.Wall

/-! # Standard representatives of marked analytic neighborhoods -/

public section
noncomputable section

namespace FormalNeighborhoods
open CategoryTheory PowerSeries TauCeti

variable {d : Data} {A B C : MarkedNeighborhood d}
  {h k : Walls d} {μ ν : ℝ}

theorem PreservesMarking.refl (A : MarkedNeighborhood d) :
    PreservesMarking A A (Iso.refl _) := by
  simp [PreservesMarking]

theorem PreservesMarking.symm {f : A.Y ≅ B.Y} (hf : PreservesMarking A B f) :
    PreservesMarking B A f.symm := by
  constructor
  · rw [← hf.1]
    simp
  · intro j r
    simpa using (hf.2 (j ≫ f.inv.app 1) r).symm

theorem PreservesMarking.trans {f : A.Y ≅ B.Y} {g : B.Y ≅ C.Y}
    (hf : PreservesMarking A B f) (hg : PreservesMarking B C g) :
    PreservesMarking A C (f ≪≫ g) := by
  constructor
  · simpa using (congrArg (· ≫ g.hom.app 0) hf.1).trans hg.1
  · intro j r
    simpa using (hf.2 j r).trans (hg.2 _ _)

/-- Every prescribed sequence is realized at any cut. -/
theorem exists_standard_model (h : Walls d) (μ : ℝ) :
    ∃ B, IsStandardModel B h μ := by
  obtain ⟨Y,P,hy,hp,_,hv⟩ := exists_wall_quotient h μ
  exact ⟨⟨Y,hy,P.e,P.normalJet 1,⟨P,1,rfl,hp.marking,rfl,1,hv⟩⟩,P,rfl,rfl,hp⟩

/-- Normalizing any adapted cylinder gives a marked isomorphism to a
standard model. The same wall sequence works at all cuts. -/
theorem MarkedNeighborhood.exists_standard (A : MarkedNeighborhood d) :
    ∃ h : Walls d, ∀ μ, ∃ B, IsStandardModel B h μ ∧ MarkedIsomorphic A B := by
  obtain ⟨P,c,he,hc,hn,hv⟩ := A.adapted
  obtain ⟨u,_,h,hh⟩ := marked_normal_form P hc hv
  refine ⟨h, fun μ ↦ ?_⟩
  obtain ⟨B,hB⟩ := exists_standard_model h μ
  refine ⟨B,hB,?_⟩
  obtain ⟨Q,hq,hq',hw⟩ := hB
  obtain ⟨D,hD⟩ := (hh μ).1.exists
  obtain ⟨f,ef,L,hL,ep⟩ := (descend_normalization P Q hc hD hw).exists
  refine ⟨f,?_,?_⟩
  · rw [← he, ← hq]
    exact ef
  · rw [hn,hq']
    apply (Cylinder.normalJet_transport hL hD.2.2.2.2.1 ep).mpr
    rw [one_mul,show 1 = 0+1 from rfl,coeff_succ_X_mul,hD.2.2.2.2.2.1]

/-- On standard models the boundary and first-order conditions suffice to
recover a lift with identity linear part. -/
theorem IsStandardModel.iso_iff (ha : IsStandardModel A h μ) (hb : IsStandardModel B k ν) :
    (MarkedIsomorphic A B ↔ h = k) ∧
      ∀ f g, PreservesMarking A B f → PreservesMarking A B g → f = g := by
  obtain ⟨P,he,hn,hp⟩ := ha
  obtain ⟨Q,he',hn',hq⟩ := hb
  have lift (f : A.Y ≅ B.Y) : PreservesMarking A B f ↔ ExtendsMarking P.p Q.p 1 0 1 f := by
    unfold PreservesMarking
    rw [← he, ← he',hn,hn']
    constructor
    · rintro ⟨ef,ej⟩
      obtain ⟨L,ep,eb⟩ := P.lift_boundary_iso Q f ef
      obtain ⟨Z,V,hL,hz⟩ := exists_coordinates_of_boundary L eb
      have hv := (Cylinder.normalJet_transport hL hz ep).mp ej
      refine ⟨Z,V,L,hL,?_,by simpa using hv,ep⟩
      rw [hz]
      funext z
      simp
    · rintro ⟨Z,V,L,hL,hz,hv,ep⟩
      have hb : coeff 0 Z = id := hz.trans (funext fun z ↦ by simp)
      exact ⟨P.boundary_descend Q hL hb ep,(Cylinder.normalJet_transport hL hb ep).mpr
        (by rw [one_mul,hv])⟩
  simpa only [MarkedIsomorphic,lift] using marked_iso_iff P Q hp hq

end FormalNeighborhoods
