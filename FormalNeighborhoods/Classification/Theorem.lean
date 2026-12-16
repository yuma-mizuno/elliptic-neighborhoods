module

public import FormalNeighborhoods.Classification.Standard
public import FormalNeighborhoods.Classification.Dual

/-! # Classification by the duals of the positive-degree theta spaces -/

public section
noncomputable section

namespace FormalNeighborhoods
open CategoryTheory

variable {d : Data}

private theorem standardComparison {A B A' B' : MarkedNeighborhood d}
    {h k : Walls d} {μ ν : ℝ} (ha : IsStandardModel A' h μ) (hb : IsStandardModel B' k ν)
    (ea : MarkedIsomorphic A A') (eb : MarkedIsomorphic B B') :
    (MarkedIsomorphic A B ↔ h = k) ∧
      ∀ f g, PreservesMarking A B f → PreservesMarking A B g → f = g := by
  obtain ⟨a,ha'⟩ := ea
  obtain ⟨b,hb'⟩ := eb
  obtain ⟨he,hu⟩ := ha.iso_iff hb
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨f,hf⟩
    exact he.mp ⟨_,(ha'.symm.trans hf).trans hb'⟩
  · intro h
    obtain ⟨f,hf⟩ := he.mpr h
    exact ⟨_,(ha'.trans hf).trans hb'.symm⟩
  · intro f g hf hg
    have e := hu _ _ ((ha'.symm.trans hf).trans hb') ((ha'.symm.trans hg).trans hb')
    simpa using congrArg (fun u ↦ a ≪≫ u ≪≫ b.symm) e

/-- Classification of marked neighborhoods by the product of the dual theta
spaces over all positive heights. Every row sequence occurs at every cut.
The equivalence reads its actual wall functionals on every standard model.
Two towers with equal invariants admit a unique marking-preserving isomorphism. -/
theorem classification (d : Data) :
    ∃ w : Quot (MarkedIsomorphic (d := d)) ≃
        ((m : ℕ+) → Module.Dual ℂ (ThetaPiece d m.val)),
      (∀ (h : Walls d) (μ : ℝ), ∃ A, IsStandardModel A h μ) ∧
      (∀ A h μ, IsStandardModel A h μ →
        w (Quot.mk _ A) = fun m : ℕ+ ↦ wallValue h m.val) ∧
      ∀ A B, (MarkedIsomorphic A B ↔ w (Quot.mk _ A) = w (Quot.mk _ B)) ∧
        ∀ f g, PreservesMarking A B f → PreservesMarking A B g → f = g := by
  choose h hh using fun A : MarkedNeighborhood d ↦ A.exists_standard
  have cmp (A B : MarkedNeighborhood d) :
      (MarkedIsomorphic A B ↔ h A = h B) ∧
        ∀ f g, PreservesMarking A B f → PreservesMarking A B g → f = g := by
    obtain ⟨A',ha,ea⟩ := hh A 0
    obtain ⟨B',hb,eb⟩ := hh B 0
    exact standardComparison ha hb ea eb
  have read (A : MarkedNeighborhood d) (k : Walls d) (μ : ℝ) (ha : IsStandardModel A k μ) :
      h A = k := by
    obtain ⟨B,hb,eb⟩ := hh A 0
    exact ((ha.iso_iff hb).1.mp eb).symm
  let rows : Quot (MarkedIsomorphic (d := d)) → Walls d :=
    Quot.lift h fun A B e ↦ (cmp A B).1.mp e
  have bij : Function.Bijective rows := by
    constructor
    · intro a b
      induction a using Quot.inductionOn with
      | _ A =>
        induction b using Quot.inductionOn with
        | _ B => exact fun e ↦ Quot.sound ((cmp A B).1.mpr e)
    · intro k
      obtain ⟨A,ha⟩ := exists_standard_model k 0
      exact ⟨Quot.mk _ A,read A k 0 ha⟩
  let w := (Equiv.ofBijective rows bij).trans (Equiv.ofBijective _ (wallValue_bijective d))
  refine ⟨w,exists_standard_model,?_,fun A B ↦ ⟨?_,(cmp A B).2⟩⟩
  · intro A k μ ha
    change (fun m : ℕ+ ↦ wallValue (h A) m.val) = _
    rw [read A k μ ha]
  · exact ⟨fun e ↦ congrArg w (Quot.sound e),
      fun e ↦ (cmp A B).1.mpr (congrArg rows (w.injective e))⟩

end FormalNeighborhoods
