module

public import EllipticNeighborhoods.Projection.GaussianVariation
public import TauCeti.RingTheory.LaurentSeries.Substitution.Coordinate

/-! The strict-coordinate variation and its Laurent residue pairing. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries HahnSeries
open scoped LaurentSeries

/-- At fixed strict coordinate, the pulled-back derivative of the transformed
potential is obtained by dividing the original derivative by the logarithmic Jacobian. -/
theorem strict_parameter_variation {A : ℂ → ℂ⟦X⟧} {A' : ℂ⟦X⟧} {z : ℂ} (c : ℂ)
    (hA : HasSeriesDerivAt A A' z) (h0 : ∀ w, constantCoeff (C c * A w) = 0) :
    let I := fun w ↦ (exponentialCoordinate (C c * A w) (h0 w)).substAlgEquiv
    let G := fun w ↦ (I w).symm (A w)
    let J := 1 + C c * euler (A z)
    HasSeriesDerivAt G (seriesDeriv G z) z ∧ IsUnit J ∧ J * I z (seriesDeriv G z) = A' := by
  intro I G J
  have hB : HasSeriesDerivAt (fun w ↦ C c * A w) (C c * A') z := by
    simpa only [zero_mul, zero_add] using (HasSeriesDerivAt.const (C c) z).mul hA
  obtain ⟨hG, hchain⟩ := subst_parameter_seriesDeriv hA hB h0
  have he (F : ℂ⟦X⟧) : euler (C c * F) = C c * euler F := by
    ext m
    simp only [coeff_euler, coeff_C_mul]
    ring
  have hJ : IsUnit J := by
    change IsUnit (1 + C c * euler (A z))
    rw [← he]
    exact isUnit_exponentialJacobian
  have heuler : euler (A z) = J * I z (euler (G z)) := by
    have hh := euler_subst_exponentialCoordinate (G z) (h0 z)
    change euler (I z (G z)) = (1 + euler (C c * A z)) * I z (euler (G z)) at hh
    rw [show I z (G z) = A z from (I z).apply_symm_apply _, he] at hh
    exact hh
  refine ⟨hG,hJ,?_⟩
  change A' = I z (seriesDeriv G z) + (C c * A') * I z (euler (G z)) at hchain
  dsimp only [J] at heuler ⊢
  linear_combination -(1+C c*euler (A z))*hchain + C c*A'*heuler

/-- A wall-direction derivative for the unprimed field, with the completion derivative
given as wall data. -/
theorem fieldA_hasSeriesDerivAt_initial {d : Data} (h ξ η : Walls d) (s : ℝ) (u x : ℂ)
    (hη : ∀ m j, HasDerivAt (fun t : ℂ ↦ completion (h+t • ξ) u m j) (η m j) 0) :
    HasSeriesDerivAt (fun t : ℂ ↦ fieldA d (completion (h+t • ξ) u) s u x)
      (fieldA d η s u x) 0 := by
  intro m
  simp only [coeff_fieldA]
  exact ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦
    (hη m j).mul_const (modeSum d m j s u x))).const_mul (-kappa⁻¹))

/-- The initial-condition variation of the strict Gaussian potential satisfies the
Jacobian formula at every coefficient. -/
theorem primedFieldA_initial_variation {d : Data} (h ξ η : Walls d) (s : ℝ) (u x : ℂ)
    (hη : ∀ m j, HasDerivAt (fun t : ℂ ↦ completion (h+t • ξ) u m j) (η m j) 0) :
    let A := fieldA d (completion h u) s u x
    let I := (fieldCoordinate d (completion h u) s u x).substAlgEquiv
    let c := (d.τ-u)⁻¹
    let G := fun t : ℂ ↦ primedFieldA d (completion (h+t • ξ) u) s u x
    HasSeriesDerivAt G (seriesDeriv G 0) 0 ∧
      IsUnit (1 + C c * euler A) ∧ (1 + C c * euler A) * I (seriesDeriv G 0) = fieldA d η s u x := by
  simpa only [zero_smul,add_zero,primedFieldA,fieldCoordinate,transverseLog] using strict_parameter_variation (d.τ-u)⁻¹
    (fieldA_hasSeriesDerivAt_initial h ξ η s u x hη)
    (fun t ↦ constantCoeff_transverseLog d (completion (h+t • ξ) u) s u x)

/-- A formal coordinate preserves the Laurent constant term with its logarithmic Jacobian. -/
theorem residue_substitution {L : ℂ⟦X⟧} (hL : constantCoeff L = 0) (f : ℂ⸨X⸩) :
    let φ := exponentialCoordinate L hL
    let J := (1 + euler L : ℂ⟦X⟧)
    (TauCeti.LaurentSeries.substAlgEquiv φ f * (J : ℂ⸨X⸩)).coeff 0 = f.coeff 0 := by
  intro φ J
  let v : ℂ⸨X⸩ := single 1 1
  let Φ : ℂ⸨X⸩ := (φ.toPowerSeries : ℂ⸨X⸩)
  let σ := TauCeti.LaurentSeries.substAlgEquiv φ
  have hcoef (g : ℂ⸨X⸩) : (g * v⁻¹).coeff (-1) = g.coeff 0 := by
    simp only [v, inv_single, inv_one, coeff_mul_single, sub_self, mul_one]
  have hV : v ≠ 0 := by
    intro he
    have e := congrArg (fun F : ℂ⸨X⸩ ↦ F.coeff 1) he
    simp [v] at e
  have hΦ : Φ ≠ 0 := (TauCeti.LaurentSeries.isUnit_coe_toPowerSeries φ).ne_zero
  have hσ : σ v = Φ := TauCeti.LaurentSeries.substAlgEquiv_single_one φ
  have he : v * LaurentSeries.derivative ℂ Φ = (J : ℂ⸨X⸩) * Φ := by
    have hh := congrArg (fun P : ℂ⟦X⟧ ↦ (P : ℂ⸨X⸩)) (euler_exponentialCoordinate hL)
    simpa only [J, Φ, φ, v, euler, PowerSeries.coe_mul, PowerSeries.coe_derivative,
      PowerSeries.coe_X] using hh
  have hD : LaurentSeries.derivative ℂ Φ = (J : ℂ⸨X⸩) * Φ * v⁻¹ := by
    calc
      _ = v⁻¹ * (v * LaurentSeries.derivative ℂ Φ) := (inv_mul_cancel_left₀ hV _).symm
      _ = _ := by rw [he]; ring
  have hres := TauCeti.LaurentSeries.coeff_neg_one_substAlgEquiv_mul_derivative φ (f * v⁻¹)
  change (σ (f * v⁻¹) * LaurentSeries.derivative ℂ Φ).coeff (-1) = (f * v⁻¹).coeff (-1) at hres
  rw [map_mul, map_inv₀, hσ, hD, hcoef] at hres
  have hcancel : (σ f * Φ⁻¹) * ((J : ℂ⸨X⸩) * Φ * v⁻¹) = (σ f * (J : ℂ⸨X⸩)) * v⁻¹ := by
    rw [show (σ f * Φ⁻¹) * ((J : ℂ⸨X⸩) * Φ * v⁻¹) =
      (Φ⁻¹ * Φ) * ((σ f * (J : ℂ⸨X⸩)) * v⁻¹) by ring, inv_mul_cancel₀ hΦ, one_mul]
  rwa [hcancel, hcoef] at hres

/-- The logarithmic Jacobian in Laurent residue substitution cancels the Jacobian in
the strict-coordinate variation of the potential. -/
theorem strict_variation_residue {L : ℂ⟦X⟧} (hL : constantCoeff L = 0)
    (F : ℂ⸨X⸩) (A' B' : ℂ⟦X⟧)
    (hvariation : (1 + euler L) * (exponentialCoordinate L hL).substAlgEquiv B' = A') :
    (((B' : ℂ⸨X⸩) * F).coeff 0) =
      (((A' : ℂ⸨X⸩) * TauCeti.LaurentSeries.substAlgEquiv (exponentialCoordinate L hL) F).coeff 0) := by
  have hh := residue_substitution hL ((B' : ℂ⸨X⸩) * F)
  dsimp only at hh
  rw [map_mul, TauCeti.LaurentSeries.substAlgEquiv_coe] at hh
  have he :
      ((exponentialCoordinate L hL).substAlgEquiv B' : ℂ⟦X⟧) * (1 + euler L) = A' :=
    (mul_comm _ _).trans hvariation
  rw [mul_right_comm, ← PowerSeries.coe_mul, he] at hh
  exact hh.symm

end EllipticNeighborhoods
