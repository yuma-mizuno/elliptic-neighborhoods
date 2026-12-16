module

public import FormalNeighborhoods.Cylinder.Additive

/-!
# Lifting sections to the next thickening

A regular section on the punctured cylinder extends across one further order of nilpotents. The
top-layer ambiguity is expressed by a scalar holomorphic function.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
variable {X Y Z : LocallyRingedSpace.{0}} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
open TauCeti
open scoped Manifold ContDiff


variable {D E F : Diagram} {i j k : ℕ}
open LocallyRingedSpace holomorphicStructureSheaf Function.Periodic
variable {d : Data}


variable {m : ℕ} {e : Quotient.elliptic d ≅ D.obj 0}

/-- A family of stalk elements regular at every nonzero point of the multiplicative coordinate
plane. -/
abbrev Good (e : Quotient.elliptic d ≅ D.obj 0) (m : ℕ) :=
  {s : Sections D (base e) m // ∀ z, z ≠ 0 → Reg D (base e) m s z}

/-- A regular punctured-cylinder section lifts to the next thickening with the prescribed reduction
at every nonzero point. -/
theorem extend_one (hD : IsSmoothFormalSurface D) (s : Good e m) :
    ∃ b : Good e (m+1), ∀ z, z ≠ 0 → cutTo D (base e z) (Nat.le_succ m) (b.val z) = s.val z := by
  obtain ⟨P⟩ := basisPower hD e (Nat.succ_pos m)
  let I := {z : ℂ // z ≠ 0}
  have local_lift (i : I) := lift_reg hD (base_cont e i.property)
    (Nat.le_succ m) (s.property i i.property)
  choose a ha ea using local_lift
  choose U hu ho hi using fun i : I ↦ mem_nhds_iff.mp
    ((eventually_ne_nhds i.property).and ((ha i).eventually.and (ea i)))
  have hn i z (h : z ∈ U i) : z ≠ 0 := (hu i h).1
  have hr i z (h : z ∈ U i) : Reg D (base e) (m+1) (a i) z := (hu i h).2.1
  have hd i j z (h : z ∈ U i) (g : z ∈ U j) : P.a z ^ (m+1) ∣ a i z - a j z := by
    rw [← (P.par z (hn i z h)).top hD (Nat.succ_pos m) (i := m) rfl,
      map_sub,(hu i h).2.2,(hu j g).2.2,sub_self]
  obtain ⟨b,hb,eb⟩ := correct hD P ho hn a hr hd
  let c i := a i - term e hD P.a (b i)
  have hc i z (h : z ∈ U i) : Reg D (base e) (m+1) (c i) z := by
    have hz := hn i z h
    exact (hr i z h).sub (term_reg hD (Nat.succ_pos m) hz
      ((eventually_ne_nhds hz).mono P.par) (P.reg z hz) (hb i z h))
  have ec i j z (h : z ∈ U i) (g : z ∈ U j) : c i z = c j z := by
    unfold c
    rw [Pi.sub_apply,Pi.sub_apply]
    linear_combination -(eb i j z h g)
  have cov z (hz : z ≠ 0) : ∃ i, z ∈ U i := ⟨⟨z,hz⟩,hi _⟩
  obtain ⟨t,ht,et⟩ := patch ho cov c hc ec
  refine ⟨⟨t,ht⟩,fun z hz ↦ ?_⟩
  obtain ⟨i,h⟩ := cov z hz
  change cutTo _ _ _ (t z) = _
  rw [et i z h,show c i z = _ from Pi.sub_apply _ _ z,map_sub,(hu i h).2.2,sub_eq_self]
  exact ((P.par z hz).top hD (Nat.succ_pos m) (i := m) rfl _).mpr ⟨_,rfl⟩

end FormalNeighborhoods.CylinderCover
