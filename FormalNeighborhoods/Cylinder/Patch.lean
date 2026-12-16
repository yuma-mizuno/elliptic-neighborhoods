module

public import FormalNeighborhoods.Cylinder.Term

/-!
# Patching regular families of stalk elements

Local regular families on a cover of the punctured plane glue when they agree on each overlap.
At first order any element of the top layer is a scalar multiple of the normal parameter.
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


variable {ι : Type*} {m : ℕ} {e : Quotient.elliptic d ≅ D.obj 0}

/-- Compatible regular families on a cover of the punctured plane give one regular family agreeing
with each restriction. -/
theorem patch {U : ι → Set ℂ} (ho : ∀ i, IsOpen (U i))
    (hcov : ∀ z, z ≠ 0 → ∃ i, z ∈ U i)
    (s : ι → Sections D (base e) m) (hr : ∀ i z, z ∈ U i → Reg D (base e) m (s i) z)
    (he : ∀ i j z, z ∈ U i → z ∈ U j → s i z = s j z) :
    ∃ b : Sections D (base e) m, (∀ z, z ≠ 0 → Reg D (base e) m b z) ∧
      ∀ i z, z ∈ U i → b z = s i z := by
  classical
  let b : Sections D (base e) m := fun z ↦
    if h : ∃ i, z ∈ U i then s h.choose z else 0
  have eq i z (h : z ∈ U i) : b z = s i z := by
    have hc : ∃ j, z ∈ U j := ⟨i,h⟩
    rw [show b z = s hc.choose z from by unfold b; rw [dite_eq_left hc]]
    exact he _ _ _ hc.choose_spec h
  refine ⟨b,fun z hz ↦ ?_,eq⟩
  obtain ⟨i,hi⟩ := hcov z hz
  exact (hr i z hi).congr (((ho i).eventually_mem hi).mono fun u hu ↦ (eq i u hu).symm)

/-- A regular first-order top-layer element agrees locally with its scalar coefficient times the
parameter. -/
theorem one_term (hD : IsSmoothFormalSurface D)
    {a b : Sections D (base e) 1} {w : ℂ} (hw : w ≠ 0)
    (ha : ∀ᶠ u in 𝓝 w, Parameter D (base e u) (a u))
    (hra : Reg D (base e) 1 a w) (hrb : Reg D (base e) 1 b w)
    (hb : Parameter D (base e w) (b w))
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f w) (hg : AnalyticAt ℂ g w)
    (he : ∀ᶠ u in 𝓝 w, ratio e a b u * g u = f u) :
    term e hD a f w = term e hD b g w := by
  obtain ⟨c,hc,ec⟩ := regular_division (base_cont e hw) hra hrb
    ((ha.self_of_nhds _).mp hb.vanishes)
  rw [term,term,pow_one,pow_one,ec.self_of_nhds,mul_assoc]
  apply (show a w ^ 1 * _ = a w ^ 1 * _ → _ by rw [pow_one]; exact id)
  rw [ha.self_of_nhds.coefficient_unique hD Nat.one_pos,upTo_spec,map_mul,upTo_spec]
  refine value_eq e hw (scalar_reg e hw hf)
    ((regular_cut hc (Nat.zero_le 1)).mul (scalar_reg e hw hg)) ?_
  filter_upwards [ec,ha,he,hf.eventually_analyticAt,hg.eventually_analyticAt,
    eventually_ne_nhds hw] with t et ht eh ft gt nt
  have ed : b t = a t ^ 1 * c t := by rwa [pow_one]
  rw [Pi.mul_apply,map_mul,scalar_value e nt ft,scalar_value e nt gt,← eh,ratio_eq hD Nat.one_pos ht ed]

end FormalNeighborhoods.CylinderCover
