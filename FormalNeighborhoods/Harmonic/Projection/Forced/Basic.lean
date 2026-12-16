module

public import FormalNeighborhoods.Harmonic.Projection.OperatorVariation
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive

/-! The inhomogeneous Hamiltonian equation for the variation of transport. -/

public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set MeasureTheory
open scoped Topology ContDiff

namespace Forced

variable (B V : HamiltonPath) (a : ℝ)

private def step (m : ℕ) (prev : ∀ j < m, TransportRow) : TransportRow := by
  let r := fun j : Fin m ↦ prev j.val j.isLt
  let g := fun q : ℝ × ℂ ↦ coeff m (V.field q.1) q.2 +
    transportForcing B m (fun j ↦ (r j).val) q
  have hg : Continuous g := (V.continuous m).add (transportForcing_continuous B m r)
  have he (t : ℝ) : Differentiable ℂ (fun z ↦ g (t,z)) :=
    (show Differentiable ℂ (coeff m (V.field t)) from
      fun z ↦ (V.entire t m z).differentiableAt).add (transportForcing_entire B m r t)
  refine ⟨fun q ↦ ∫ t in a..q.1, g (t,q.2), ?_, fun t z ↦
    (deriv_parametricPrimitive hg he a t z).differentiableAt⟩
  have h := intervalIntegral.continuous_parametric_primitive_of_continuous
    (f := fun z t ↦ g (t,z)) (a₀ := a) (μ := volume) (hg.comp continuous_swap)
  exact h.comp continuous_swap

private def rows : ℕ → TransportRow :=
  Nat.lt_wfRel.wf.fix (C := fun _ ↦ TransportRow) (step B V a)

/-- The solution of the inhomogeneous Hamiltonian variation equation with zero initial data. -/
def solution (t : ℝ) : entireSeries :=
  ⟨PowerSeries.mk fun j z ↦ (rows B V a j).val (t,z), by
    intro j z
    rw [coeff_mk]
    exact ((rows B V a j).property.2 t).analyticAt z⟩

private theorem coeff_solution (t : ℝ) (j : ℕ) :
    coeff j (solution B V a t).val = fun z ↦ (rows B V a j).val (t,z) := by
  rw [solution,coeff_mk]

theorem continuous (j : ℕ) :
    Continuous (fun q : ℝ × ℂ ↦ coeff j (solution B V a q.1).val q.2) := by
  simp only [coeff_solution]
  exact (rows B V a j).property.1

/-- The inhomogeneous bracket expression for the derivative of the forced solution. -/
@[expose] def rhs (t : ℝ) : Series := V.field t + bracket (B.field t) (solution B V a t).val

theorem rhs_continuous (j : ℕ) : Continuous (fun q : ℝ × ℂ ↦ coeff j (rhs B V a q.1) q.2) := by
  let r := fun k : Fin j ↦ rows B V a k.val
  simp only [rhs,map_add,Pi.add_apply,coeff_bracket_forcing B (fun t ↦ (solution B V a t).val)]
  simp only [coeff_solution]
  exact (V.continuous j).add (transportForcing_continuous B j r)

theorem rhs_entire (t : ℝ) : Entire (rhs B V a t) := by
  let U : entireSeries := ⟨B.field t,B.entire t⟩
  unfold rhs
  apply (V.entire t).add
  change Entire (bracket U.val _)
  rw [← poissonBracket_apply]
  exact (poissonBracket _ _).property

theorem integral (t : ℝ) (j : ℕ) (z : ℂ) :
    coeff j (solution B V a t).val z = ∫ s in a..t, coeff j (rhs B V a s) z := by
  rw [coeff_solution]
  have h := Nat.lt_wfRel.wf.fix_eq (C := fun _ ↦ TransportRow) (step B V a) j
  change rows B V a j = step B V a j (fun k _ ↦ rows B V a k) at h
  rw [h]
  change (∫ r in a..t, coeff j (V.field r) z +
    transportForcing B j (fun k ↦ (rows B V a k.val).val) (r,z)) = _
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [rhs,map_add,Pi.add_apply,coeff_bracket_forcing B (fun t ↦ (solution B V a t).val)]
  simp only [coeff_solution]

theorem initial : solution B V a a = 0 := by
  apply Subtype.ext
  ext j z
  rw [integral,intervalIntegral.integral_same]
  simp

theorem deriv (t : ℝ) :
    SeriesDerivative (fun s ↦ (solution B V a s).val) (rhs B V a t) t := by
  intro j z
  simp_rw [integral]
  have hc : Continuous (fun r ↦ coeff j (rhs B V a r) z) :=
    (rhs_continuous B V a j).comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem deriv_dz (t : ℝ) :
    SeriesDerivative (fun s ↦ dz (solution B V a s).val) (dz (rhs B V a t)) t := by
  intro j z
  have hc := rhs_continuous B V a j
  have hd (r : ℝ) : Differentiable ℂ (coeff j (rhs B V a r)) :=
    fun w ↦ (rhs_entire B V a r j w).differentiableAt
  have hg : Continuous (fun r ↦ _root_.deriv (coeff j (rhs B V a r)) z) :=
    (continuous_deriv_family hc hd).comp (continuous_id.prodMk continuous_const)
  have he (s : ℝ) : coeff j (dz (solution B V a s).val) z =
      ∫ r in a..s, _root_.deriv (coeff j (rhs B V a r)) z := by
    rw [coeff_dz,show coeff j (solution B V a s).val = _ from funext (integral B V a s j)]
    exact (deriv_parametricPrimitive hc hd a s z).deriv
  simp_rw [he,coeff_dz]
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

theorem positive (t : ℝ) : JetEq 1 (solution B V a t).val 0 := by
  intro j hj
  rw [show j = 0 by omega,map_zero]
  funext z
  rw [integral]
  have e (s : ℝ) : coeff 0 (rhs B V a s) z = 0 := by
    have hh : JetEq 1 (B.field s) 0 :=
      fun j hj ↦ by rw [show j = 0 by omega,B.positive,map_zero]
    rw [rhs,map_add,V.positive,zero_add,bracket_order hh (eqBelow_zero _ _) 0 (by decide),map_zero]
    rfl
  simp [e]

theorem bracket_deriv (F : entireSeries) (s : ℝ) :
    SeriesDerivative (fun t ↦ bracket (solution B V a t).val (transport B a t F).val)
      (bracket (V.field s) (transport B a s F).val +
        bracket (B.field s) (bracket (solution B V a s).val (transport B a s F).val)) s := by
  let G := transport B a s F
  let K := solution B V a s
  let U : entireSeries := ⟨B.field s,B.entire s⟩
  let W : entireSeries := ⟨V.field s,V.entire s⟩
  have hd : SeriesDerivative (fun t ↦ (transport B a t F).val)
      (bracket (B.field s) G.val) s := fun j z ↦ (transport_solves B a F).equation j s z
  have he := (deriv B V a s).bracket hd (deriv_dz B V a s) (transport_timeDeriv_dz B a F s)
  have ej : bracket (B.field s) (bracket K.val G.val) =
      bracket (bracket (B.field s) K.val) G.val + bracket K.val (bracket (B.field s) G.val) := by
    simpa only [hamiltonianDerivation_apply,Subalgebra.coe_add] using
      congrArg Subtype.val (hamiltonian_jacobi U K G)
  have el : bracket (rhs B V a s) G.val =
      bracket (V.field s) G.val + bracket (bracket (B.field s) K.val) G.val := by
    have e := LinearMap.congr_fun (map_add poissonBracket W (poissonBracket U K)) G
    simpa only [LinearMap.add_apply,poissonBracket_apply,Subalgebra.coe_add,rhs] using!
      congrArg Subtype.val e
  rw [el,add_assoc,← ej] at he
  exact he

end Forced

/-- The coefficientwise derivative of a varying Hamiltonian path at zero, regarded as a Hamiltonian
path. -/
@[expose] def variationPath (B : ℂ → HamiltonPath) (h : Varies (fun t ↦ (B t).field)) :
    HamiltonPath where
  field s := variation (fun t ↦ (B t).field s)
  entire s := (h.atPoint s).entire (fun t ↦ (B t).entire _)
  positive s := by
    funext z
    rw [coeff_variation]
    simp [HamiltonPath.positive]
  continuous j := by
    obtain ⟨S,c,he⟩ := (h j).derivative_samples
    simp only [coeff_variation,show ∀ q : ℝ × ℂ,
      deriv (fun t ↦ coeff j ((B t).field q.1) q.2) 0 = _ from he]
    exact continuous_finsetSum _ fun t _ ↦ ((B t).continuous j).const_mul _

theorem transport_infinitesimal (B : ℂ → HamiltonPath) (h : Varies (fun t ↦ (B t).field))
    (a b : ℝ) :
    Infinitesimal (fun t ↦ (transportAlgEquiv (B t) a b).toAlgHom)
      (Forced.solution (B 0) (variationPath B h) a b) := by
  intro F
  let V := variationPath B h
  let U := B 0
  let T := fun t s ↦ (transport (B t) a s F).val
  let K := Forced.solution U V a
  let D := fun s ↦ variation (fun t ↦ T t s)
  have he : Varies T :=
    Varies.transport (B := fun t _ ↦ B t) (F := fun _ _ ↦ F)
      (h.comp Prod.snd) (Varies.const _) (fun _ ↦ a) id
  have ed (s) : Entire (D s) := (he.atPoint s).entire fun t ↦ (transport (B t) a s F).property
  have hd (s) : SeriesDerivative D
      (bracket (V.field s) (T 0 s) + bracket (U.field s) (D s)) s := by
    have hs := he.swap (s := s) (g := fun t ↦ bracket ((B t).field s) (T t s))
      (fun t j z ↦ (transport_solves (B t) a F).equation j s z)
    have hbr := (h.atPoint s).bracket (he.atPoint s) (fun t ↦ (B t).entire _)
      (fun t ↦ (transport (B t) a s F).property)
    have eq : variation (fun t ↦ bracket ((B t).field s) (T t s)) =
        bracket (V.field s) (T 0 s) + bracket (U.field s) (D s) := by
      ext j z
      rw [coeff_variation]
      exact (hbr j z).deriv
    rw [eq] at hs
    exact hs
  let E := fun s ↦ D s - bracket (K s).val (T 0 s)
  have hsol : SolvesTransport U a 0 E := by
    constructor
    · have hinit : D a = 0 := by
        ext j z
        simp [D,T,coeff_variation,transport_refl]
      have hzero : bracket 0 (T 0 a) = 0 := by
        simpa only [poissonBracket_apply,Subalgebra.coe_zero] using congrArg Subtype.val
          (show poissonBracket 0 (transport U a a F) = 0 by rw [map_zero,LinearMap.zero_apply])
      unfold E K
      rw [hinit,Forced.initial,Subalgebra.coe_zero,hzero,sub_zero]
    · intro j s z
      have hh := (hd s).sub (Forced.bracket_deriv U V a F s)
      have es : bracket (U.field s) (E s) = bracket (U.field s) (D s) -
          bracket (U.field s) (bracket (K s).val (T 0 s)) := by
        let W : entireSeries := ⟨U.field s,U.entire s⟩
        let J : entireSeries := ⟨D s,ed s⟩
        simpa only [poissonBracket_apply,Subalgebra.coe_sub,E] using! congrArg Subtype.val
          (map_sub (poissonBracket W) J (poissonBracket (K s) (transport U a s F)))
      rw [es]
      exact (hh j z).congr_deriv (by
        dsimp only [T,U,K]
        rw [add_sub_add_left_eq_sub])
  have e := congrFun (transport_unique hsol (transport_solves U a 0)) b
  have hz : transport U a b 0 = 0 := by rw [← transportAlgEquiv_apply,map_zero]
  rw [hz,Subalgebra.coe_zero] at e
  have hb := (he.atPoint b).hasDeriv
  change SeriesDerivative (fun t ↦ T t b) (D b) 0 at hb
  rw [sub_eq_zero.mp e] at hb
  have et (t) : (transportAlgEquiv (B t) a b).toAlgHom F = transport (B t) a b F :=
    transportAlgEquiv_apply _ _ _ _
  simp only [et,poissonBracket_apply]
  exact hb

end FormalNeighborhoods
