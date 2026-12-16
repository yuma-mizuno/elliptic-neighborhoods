module

public import FormalNeighborhoods.Cylinder.Power

/-!
# Corrections of local lifts

Differences of local lifts in the top nilpotent layer are scalar multiples of a parameter power.
On overlaps these scalars form an additive cocycle, so corrections by holomorphic functions give
lifts that agree.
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


variable {m : ℕ} {e : Quotient.elliptic d ≅ D.obj 0}

/-- The scalar coefficients of three successive differences in the top nilpotent layer sum to zero.
-/
theorem ratio_cycle (hD : IsSmoothFormalSurface D) (hm : 1 ≤ m)
    {w : ℂ} {a s t u : Sections D (base e) m}
    (ha : Parameter D (base e w) (a w))
    (hst : a w ^ m ∣ s w - t w) (htu : a w ^ m ∣ t w - u w) :
    ratio e a (s-t) w + ratio e a (t-u) w + ratio e a (u-s) w = 0 := by
  obtain ⟨b,hb⟩ := hst
  obtain ⟨c,hc⟩ := htu
  have he : u w - s w = a w ^ m * (-(b+c)) := by
    rw [mul_neg,mul_add,← hb,← hc]; abel
  rw [ratio_eq hD hm ha hb,ratio_eq hD hm ha hc,ratio_eq hD hm ha he,
    map_neg,map_neg,map_add,map_add,add_neg_cancel]

/-- Local regular lifts with differences in the top nilpotent layer admit holomorphic overlap
corrections. -/
theorem correct {ι : Type*} (hD : IsSmoothFormalSurface D) (P : BasisPower e (m+1))
    {U : ι → Set ℂ} (ho : ∀ i, IsOpen (U i)) (hn : ∀ i z, z ∈ U i → z ≠ 0)
    (s : ι → Sections D (base e) (m+1))
    (hr : ∀ i z, z ∈ U i → Reg D (base e) (m+1) (s i) z)
    (hd : ∀ i j z, z ∈ U i → z ∈ U j → P.a z ^ (m+1) ∣ s i z - s j z) :
    ∃ b : ι → ℂ → ℂ, (∀ i z, z ∈ U i → AnalyticAt ℂ (b i) z) ∧
      ∀ i j z, z ∈ U i → z ∈ U j →
        term e hD P.a (b i) z - term e hD P.a (b j) z = s i z - s j z := by
  let c i j := ratio e P.a (s i - s j)
  have hc i j : DifferentiableOn ℂ (c i j) (U i ∩ U j) := by
    intro z h
    have hz := hn i z h.1
    obtain ⟨b,hb,eb⟩ := regular_division (base_cont e hz) (P.reg z hz)
      ((hr i z h.1).sub (hr j z h.2)) (hd i j z h.1 h.2)
    apply DifferentiableAt.differentiableWithinAt
    apply (value_hol e hz (regular_cut hb (Nat.zero_le (m+1)))).congr_of_eventuallyEq
    filter_upwards [eb,eventually_ne_nhds hz] with t et nt
    exact ratio_eq hD (Nat.succ_pos m) (P.par t nt) et
  have he i j k z (h : z ∈ U i ∩ U j ∩ U k) : c i j z + c j k z + c k i z = 0 :=
    ratio_cycle hD (Nat.succ_pos m) (P.par z (hn i z h.1.1))
      (hd i j z h.1.1 h.1.2) (hd j k z h.1.2 h.2)
  obtain ⟨b,hb,eb⟩ := exists_differentiableOn_sub_eq_of_cocycle ho hc he
  have ha i z (h : z ∈ U i) := (hb i).analyticAt ((ho i).mem_nhds h)
  refine ⟨b,ha,fun i j z hi hj ↦ ?_⟩
  have hz := hn i z hi
  refine term_sub hD (Nat.succ_pos m) hz (P.par z hz) (P.reg z hz)
    ((hr i z hi).sub (hr j z hj)) (hd i j z hi hj)
    ((eventually_ne_nhds hz).mono P.par) (ha i z hi) (ha j z hj) ?_
  filter_upwards [(ho i).eventually_mem hi,(ho j).eventually_mem hj] with t ht hu
  exact eb i j t ⟨ht,hu⟩

end FormalNeighborhoods.CylinderCover
