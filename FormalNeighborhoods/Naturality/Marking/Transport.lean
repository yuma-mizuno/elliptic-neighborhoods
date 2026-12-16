module

public import FormalNeighborhoods.Naturality.Mean.Wall

/-! Composition and inversion of linear markings, including lattice shifts. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d d' : Data} {h : Walls d} {h' : Walls d'} {μ ν : ℝ} {m : ℕ}


namespace Marking

variable (A : Marking d d')

@[simp] theorem reverse_transport (F : Series) : A.reverse.transport (A.transport F) = F := by
  ext i z
  rw [coeff_transport, coeff_transport]
  change ((A.r (A.unpoint z))⁻¹)^i * (A.r (A.unpoint z)^i * coeff i F (A.point (A.unpoint z))) = _
  rw [mark_unpoint,← mul_assoc,← mul_pow,inv_mul_cancel₀ (A.unit _),one_pow,one_mul]

@[simp] theorem transport_reverse (F : Series) : A.transport (A.reverse.transport F) = F := by
  ext i z
  rw [coeff_transport, coeff_transport]
  change A.r z^i * (((A.r (A.unpoint (A.point z)))⁻¹)^i * coeff i F (A.unpoint (A.point z))) = _
  rw [unmark_point,← mul_assoc,← mul_pow,mul_inv_cancel₀ (A.unit _),one_pow,one_mul]

theorem reverse_potential (F : Series) : A.reverse.potential (A.potential F) = F := by
  ext i z
  rw [potential,potential,coeff_C_mul,Pi.mul_apply,coeff_transport,coeff_C_mul,
    Pi.mul_apply,coeff_transport]
  change (A.α⁻¹ ^ 2)⁻¹ * ((A.r (A.unpoint z))⁻¹ ^ i * ((A.α ^ 2)⁻¹ *
    (A.r (A.unpoint z)^i * coeff i F (A.point (A.unpoint z))))) = _
  rw [mark_unpoint,inv_pow,inv_pow]
  field_simp [A.scale,A.unit]

/-- The marking induced by translation by a lattice element, with the corresponding theta
multiplier on the normal line. -/
def translation (d : Data) (l : ℤ × ℤ) : Marking d d where
  degree := rfl
  α := 1
  t := l.1 + l.2 * d.τ
  r := d.factor l
  L := AddEquiv.refl _
  scale := one_ne_zero
  regular := by unfold Data.factor; simp_rw [TauCeti.thetaFactor_def]; fun_prop
  unit := by intro z; exact TauCeti.thetaFactor_ne_zero _ _ _
  base := by intro k z; simp [Data.shift]; ring
  normal := by
    intro k z
    have e (i j : ℤ × ℤ) :
        d.factor i (d.shift j z) * d.factor j z = d.factor (i+j) z := by
      simp only [Data.factor,Data.shift,Prod.fst_add,Prod.snd_add,TauCeti.thetaFactor_add]
    change d.factor l (d.shift k z) * d.factor k z =
      d.factor k (1*z+(l.1+l.2*d.τ)) * d.factor l z
    rw [one_mul,← add_assoc,e, add_comm l k, ← e]
    rfl

theorem translation_point (d : Data) (l : ℤ × ℤ) :
    (translation d l).point = d.shift l := by
  funext z
  simp [translation,point,Data.shift,add_assoc]

theorem translation_transport (d : Data) (l : ℤ × ℤ) (F : Series) :
    (translation d l).transport F = deckPull d l F := by
  rw [transport,translation_point]
  rfl

theorem translation_potential (l : ℤ × ℤ) (c : Walls d) :
    (translation d l).potential (thetaPotential c) = thetaPotential c := by
  rw [potential,translation_transport,deckPull_thetaPotential]
  change C (fun _ : ℂ ↦ ((1 : ℂ)^2)⁻¹) * _ = _
  simp [show (fun _ : ℂ ↦ (1 : ℂ)) = 1 from rfl]

end Marking
end FormalNeighborhoods
