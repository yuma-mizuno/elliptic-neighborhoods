module

public import FormalNeighborhoods.Naturality.Transport.Walls

/-! Compare the two smooth maps into the target harmonic model, with the
same marked first jet but potentially different source potentials. -/

@[expose] public section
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


/-- A smooth formal solution with the prescribed leading marking, compatible with the target deck
action and annihilated by the source kernel operator. -/
structure MarkedSolution (t : HarmonicChart h' ν) (A : Marking d d') where
  c : Walls d
  Z : Series
  V : Series
  ez : SmoothCoeffs Z
  ev : SmoothCoeffs V
  z₀ : coeff 0 Z = A.point
  v₀ : coeff 0 V = 0
  v₁ : coeff 1 V = A.r
  kz : kernelOp d (thetaPotential c) Z = 0
  kv : kernelOp d (thetaPotential c) V = 0
  deck : ∀ l W T, HasCoordinates (t.deckLift (A.L l)) W T →
    deckPull d l Z = pull Z V W ∧ deckPull d l V = pull Z V T

namespace MarkedSolution

variable (u v : MarkedSolution t A)

theorem discrepancy_base (hm : 0 < m) (hz : JetEq m u.Z v.Z) (hv : JetEq (m+1) u.V v.V) :
    CoefficientLaw d m (coeff m u.Z - coeff m v.Z) := by
  intro l z
  obtain ⟨W,T,hl,_⟩ := t.deckLift_spec (A.L l)
  have e := (t.deckLift_leading _ hl).1
  have he := coeff_pull_diff hm (fun j hj ↦ congrFun (hz j hj) z)
    (fun j hj ↦ congrFun (hv j hj) z) (congrFun v.v₀ z) W
  rw [← (u.deck l _ _ hl).1,← (v.deck l _ _ hl).1,e,deckPull,deckPull,coeff_mk,coeff_mk] at he
  rw [Pi.sub_apply,Pi.sub_apply,mul_sub,he]
  have hD (x : ℂ) : HasDerivAt (d'.shift (A.L l)) 1 x :=
    ((hasDerivAt_id x).add_const _).add_const _
  rw [(hD _).deriv,one_mul]

theorem discrepancy_normal (hz : JetEq (m+1) u.Z v.Z) (hv : JetEq (m+1) u.V v.V) :
    CoefficientLaw d m (fun z ↦ (coeff (m+1) u.V z - coeff (m+1) v.V z) / A.r z) := by
  intro l z
  obtain ⟨W,T,hl,_⟩ := t.deckLift_spec (A.L l)
  have e := (t.deckLift_leading _ hl).2
  have et : Entire (tail T) := fun j x ↦ by rw [coeff_tail]; exact hl.regular.2.1 _ _
  have aux (w : MarkedSolution t A) : deckPull d l w.V = w.V * pull w.Z w.V (tail T) := by
    rw [(w.deck l _ _ hl).2]
    exact (congrArg (pull w.Z w.V) (x_mul_tail_of_zero hl.regular.2.2).symm).trans
      ((pull_mul_entire w.v₀ Entire.X et).trans (by rw [pull_normal _ _ w.v₀]))
  have h₁ : AgreeAt z (m+1) u.V v.V := fun i hi ↦ congrFun (hv i hi) z
  have h₂ : AgreeAt z (m+1) (pull u.Z u.V (tail T)) (pull v.Z v.V (tail T)) :=
    fun i hi ↦ congrFun (pull_agree_coordinates hz hv (tail T) i hi) z
  have he := coeff_mul_diff h₁ h₂
  rw [← aux u,← aux v, v.v₀, Pi.zero_apply,zero_mul,add_zero,coeff_zero_pull,
    coeff_tail,e,u.z₀,deckPull,deckPull,coeff_mk,coeff_mk,← mul_sub,pow_succ] at he
  have hn : d.factor l z ≠ 0 := thetaFactor_ne_zero _ _ _
  have ha := A.normal l z
  change A.r (d.shift l z) * d.factor l z = d'.factor (A.L l) (A.point z) * A.r z at ha
  field_simp [A.unit]
  apply mul_right_cancel₀ hn
  linear_combination A.r z * he - (coeff (m+1) u.V z - coeff (m+1) v.V z) * ha

end MarkedSolution
end FormalNeighborhoods
