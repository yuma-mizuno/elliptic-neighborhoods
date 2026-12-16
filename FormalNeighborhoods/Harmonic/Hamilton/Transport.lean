module

public import FormalNeighborhoods.Harmonic.Formal.Poisson
public import FormalNeighborhoods.Harmonic.Hamilton.Differential
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive

/-! Coefficientwise Hamiltonian transport along an oriented real interval. -/

public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter MeasureTheory
open scoped Interval ContDiff

/-- A positive-order Hamiltonian path with entire coefficients and joint continuity. -/
structure HamiltonPath where
  field : ℝ → Series
  positive : ∀ t, coeff 0 (field t) = 0
  entire : ∀ t, Entire (field t)
  continuous : ∀ m : ℕ, Continuous (fun q : ℝ × ℂ ↦ coeff m (field q.1) q.2)

/-- The horizontal evolution equation at every height. -/
structure SolvesTransport (B : HamiltonPath) (a : ℝ) (F : Series) (G : ℝ → Series) : Prop where
  initial : G a = F
  equation : ∀ (m : ℕ) (t : ℝ) (z : ℂ),
    HasDerivAt (fun r : ℝ ↦ coeff m (G r) z) (coeff m (bracket (B.field t) (G t)) z) t

/-- A continuous time-dependent coefficient that is holomorphic in the base variable at each time.
-/
abbrev TransportRow :=
  {f : ℝ × ℂ → ℂ // Continuous f ∧ ∀ t : ℝ, Differentiable ℂ (fun z : ℂ ↦ f (t, z))}

/-- The height-`m` bracket term formed from the already specified lower coefficients of the
transported series. -/
@[expose] def transportForcing (B : HamiltonPath) (m : ℕ)
    (prev : Fin m → ℝ × ℂ → ℂ) (q : ℝ × ℂ) : ℂ :=
  kappa⁻¹ * ∑ j : Fin m,
    (
    ((m - j.val : ℕ) : ℂ) * coeff (m - j.val) (B.field q.1) q.2 *
        deriv (fun z : ℂ ↦ prev j (q.1, z)) q.2 -
      deriv (coeff (m - j.val) (B.field q.1)) q.2 * ((j.val : ℂ) * prev j q))

theorem coeff_bracket_forcing (B : HamiltonPath) (G : ℝ → Series)
    (m : ℕ) (t : ℝ) (z : ℂ) :
    coeff m (bracket (B.field t) (G t)) z =
      transportForcing B m (fun j q ↦ coeff j.val (G q.1) q.2) (t, z) := by
  unfold bracket transportForcing
  rw [mul_comm (euler (B.field t)) (dz (G t)), mul_comm (dz (B.field t)) (euler (G t))]
  rw [coeff_C_mul]
  simp only [map_sub, Pi.mul_apply, Pi.sub_apply, coeff_mul, Finset.sum_apply,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_sub_distrib,
    coeff_euler, coeff_dz, Pi.natCast_apply]
  rw [Finset.sum_range_succ, Nat.sub_self, B.positive t]
  have hzero : deriv (0 : ℂ → ℂ) z = 0 := deriv_const z 0
  simp only [Pi.zero_apply, hzero, Nat.cast_zero, mul_zero, sub_self, add_zero,
    ← Fin.sum_univ_eq_sum_range]
  apply congrArg (fun w : ℂ ↦ kappa⁻¹ * w)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem transportForcing_continuous (B : HamiltonPath) (m : ℕ) (prev : Fin m → TransportRow) :
    Continuous (transportForcing B m (fun j ↦ (prev j).val)) := by
  unfold transportForcing
  refine (continuous_finsetSum _ fun j _ ↦ ?_).const_mul _
  have hB := B.continuous (m - j.val)
  have hBd (t : ℝ) : Differentiable ℂ (coeff (m - j.val) (B.field t)) :=
    fun z ↦ (B.entire t _ z).differentiableAt
  have hP := (prev j).property.1
  have hPz := continuous_deriv_family hP (prev j).property.2
  have hBz := continuous_deriv_family hB hBd
  exact ((hB.const_mul _).mul hPz).sub (hBz.mul (hP.const_mul _))

theorem transportForcing_entire (B : HamiltonPath) (m : ℕ) (prev : Fin m → TransportRow)
    (t : ℝ) : Differentiable ℂ (fun z ↦ transportForcing B m (fun j ↦ (prev j).val) (t, z)) := by
  unfold transportForcing
  refine (Differentiable.fun_sum fun j _ ↦ ?_).const_mul _
  have hB : Differentiable ℂ (coeff (m - j.val) (B.field t)) :=
    fun z ↦ (B.entire t (m - j.val) z).differentiableAt
  have hP := (prev j).property.2 t
  exact ((hB.const_mul _).mul hP.deriv).sub (hB.deriv.mul (hP.const_mul _))

private def transportStep (B : HamiltonPath) (a : ℝ) (F : entireSeries) (m : ℕ)
    (prev : ∀ j < m, TransportRow) : TransportRow := by
  let r := fun j : Fin m ↦ prev j.val j.isLt
  let g := transportForcing B m (fun j ↦ (r j).val)
  have hg := transportForcing_continuous B m r
  have hgz := transportForcing_entire B m r
  refine ⟨fun q ↦ coeff m F.val q.2 + ∫ t in a..q.1, g (t, q.2), ?_, ?_⟩
  · have hg' : Continuous (fun p : ℂ × ℝ ↦ g (p.2, p.1)) := hg.comp continuous_swap
    have h := intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun z t ↦ g (t, z)) (a₀ := a) (μ := volume) hg'
    have hf' : Differentiable ℂ (coeff m F.val) := fun z ↦ (F.property m z).differentiableAt
    have hf : Continuous (coeff m F.val) := hf'.continuous
    exact (hf.comp continuous_snd).add (h.comp continuous_swap)
  · intro t
    have hf : Differentiable ℂ (coeff m F.val) := fun z ↦ (F.property m z).differentiableAt
    exact hf.add (fun z ↦ (deriv_parametricPrimitive hg hgz a t z).differentiableAt)

private def transportRows (B : HamiltonPath) (a : ℝ) (F : entireSeries) : ℕ → TransportRow :=
  Nat.lt_wfRel.wf.fix (C := fun _ ↦ TransportRow) (transportStep B a F)

/-- Translate an initial series at time `a` to time `t` by integrating successively
in the normal degree. -/
def transport (B : HamiltonPath) (a t : ℝ) (F : entireSeries) : entireSeries :=
  ⟨PowerSeries.mk fun m z ↦ (transportRows B a F m).val (t, z), by
    intro m z
    rw [coeff_mk]
    exact ((transportRows B a F m).property.2 t).analyticAt z⟩

private theorem coeff_transport (B : HamiltonPath) (a t : ℝ) (F : entireSeries) (m : ℕ) :
    coeff m (transport B a t F).val = fun z ↦ (transportRows B a F m).val (t, z) := by
  simp only [transport, coeff_mk]

theorem transport_continuous (B : HamiltonPath) (a : ℝ) (F : entireSeries) (m : ℕ) :
    Continuous (fun q : ℝ × ℂ ↦ coeff m (transport B a q.1 F).val q.2) := by
  simp only [coeff_transport]
  exact (transportRows B a F m).property.1

theorem continuous_transport_bracket (B : HamiltonPath) (a : ℝ) (F : entireSeries)
    (m : ℕ) (z : ℂ) :
    Continuous (fun t ↦ coeff m (bracket (B.field t) (transport B a t F).val) z) := by
  let prev : Fin m → TransportRow := fun j ↦ transportRows B a F j.val
  have h : Continuous (fun r : ℝ ↦ transportForcing B m (fun j ↦ (prev j).val) (r, z)) :=
    (transportForcing_continuous B m prev).comp (continuous_id.prodMk continuous_const)
  simp_rw [coeff_bracket_forcing B (fun r ↦ (transport B a r F).val)]
  simpa only [coeff_transport, prev, Prod.mk.eta] using h

theorem coeff_transport_eq_integral (B : HamiltonPath) (a t : ℝ) (F : entireSeries) (m : ℕ) (z : ℂ) :
    coeff m (transport B a t F).val z =
      coeff m F.val z + ∫ r in a..t, coeff m (bracket (B.field r) (transport B a r F).val) z := by
  rw [coeff_transport]
  have h := Nat.lt_wfRel.wf.fix_eq (C := fun _ ↦ TransportRow)
    (transportStep B a F) m
  change transportRows B a F m = transportStep B a F m (fun j _ ↦ transportRows B a F j) at h
  rw [h]
  change coeff m F.val z + ∫ r in a..t, _ = _
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  change _ = coeff m (bracket (B.field r) ((fun r ↦ (transport B a r F).val) r)) z
  rw [coeff_bracket_forcing B (fun r ↦ (transport B a r F).val) m r z]
  simp only [coeff_transport]

theorem transport_solves (B : HamiltonPath) (a : ℝ) (F : entireSeries) :
    SolvesTransport B a F.val (fun t ↦ (transport B a t F).val) := by
  constructor
  · ext m z
    rw [coeff_transport_eq_integral, intervalIntegral.integral_same, add_zero]
  · intro m t z
    rw [coeff_bracket_forcing B (fun r ↦ (transport B a r F).val) m t z]
    let g : ℝ → ℂ := fun r ↦
      transportForcing B m (fun j q ↦ coeff j.val (transport B a q.1 F).val q.2) (r, z)
    have hg : Continuous g := by
      let prev : Fin m → TransportRow := fun j ↦ transportRows B a F j.val
      have hcont : Continuous (fun r : ℝ ↦ transportForcing B m (fun j ↦ (prev j).val) (r, z)) :=
        (transportForcing_continuous B m prev).comp (continuous_id.prodMk continuous_const)
      simpa only [g, coeff_transport, prev, Prod.mk.eta] using hcont
    have he : (fun r : ℝ ↦ coeff m (transport B a r F).val z) =
        (fun r : ℝ ↦ coeff m F.val z + ∫ w in a..r, g w) := by
      funext r
      rw [coeff_transport_eq_integral]
      congr 1
      apply intervalIntegral.integral_congr
      intro w _
      exact coeff_bracket_forcing B (fun r ↦ (transport B a r F).val) m w z
    rw [he]
    exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add _

theorem transport_unique {B : HamiltonPath} {a : ℝ} {F : Series} {G K : ℝ → Series}
    (hG : SolvesTransport B a F G) (hK : SolvesTransport B a F K) : G = K := by
  suffices he : ∀ m t, coeff m (G t) = coeff m (K t) from
    funext fun t ↦ PowerSeries.ext fun m ↦ he m t
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t
    funext z
    have hforce (r : ℝ) : coeff m (bracket (B.field r) (G r)) z =
        coeff m (bracket (B.field r) (K r)) z := by
      rw [coeff_bracket_forcing, coeff_bracket_forcing]
      have he : (fun (j : Fin m) (q : ℝ × ℂ) ↦ coeff j.val (G q.1) q.2) =
          fun (j : Fin m) (q : ℝ × ℂ) ↦ coeff j.val (K q.1) q.2 := by
        funext j q
        rw [ih j.val j.isLt q.1]
      rw [he]
    have hd (r : ℝ) : HasDerivAt (fun p : ℝ ↦ coeff m (G p) z - coeff m (K p) z) 0 r := by
      simpa only [hforce r, sub_self] using (hG.equation m r z).fun_sub (hK.equation m r z)
    have hh := is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) t a
    rwa [hG.initial, hK.initial, sub_self, sub_eq_zero] at hh

theorem transport_refl (B : HamiltonPath) (a : ℝ) (F : entireSeries) :
    transport B a a F = F := Subtype.ext (transport_solves B a F).initial

theorem transport_trans (B : HamiltonPath) (a b c : ℝ) (F : entireSeries) :
    transport B b c (transport B a b F) = transport B a c F := by
  have hg := transport_solves B b (transport B a b F)
  have hk : SolvesTransport B b (transport B a b F).val
      (fun t ↦ (transport B a t F).val) :=
    ⟨rfl, (transport_solves B a F).equation⟩
  exact Subtype.ext (congrFun (transport_unique hg hk) c)

theorem transport_injective (B : HamiltonPath) (a b : ℝ) : Function.Injective (transport B a b) := by
  intro F G he
  have h := congrArg (transport B b a) he
  simpa only [transport_trans, transport_refl] using h

/-- Coefficientwise existence of the stated time derivative at a fixed real time. -/
@[expose] def HasTimeDerivAt (F : ℝ → Series) (D : Series) (t : ℝ) : Prop :=
  ∀ (m : ℕ) (z : ℂ), HasDerivAt (fun r : ℝ ↦ coeff m (F r) z) (coeff m D z) t

private theorem HasTimeDerivAt.add {F G : ℝ → Series} {D E : Series} {t : ℝ}
    (hF : HasTimeDerivAt F D t) (hG : HasTimeDerivAt G E t) :
    HasTimeDerivAt (fun r ↦ F r + G r) (D + E) t := by
  intro m z
  simpa only [map_add, Pi.add_apply] using (hF m z).fun_add (hG m z)

private theorem HasTimeDerivAt.sub {F G : ℝ → Series} {D E : Series} {t : ℝ}
    (hF : HasTimeDerivAt F D t) (hG : HasTimeDerivAt G E t) :
    HasTimeDerivAt (fun r ↦ F r - G r) (D - E) t := by
  intro m z
  simpa only [map_sub, Pi.sub_apply] using (hF m z).fun_sub (hG m z)

private theorem HasTimeDerivAt.mul {F G : ℝ → Series} {D E : Series} {t : ℝ}
    (hF : HasTimeDerivAt F D t) (hG : HasTimeDerivAt G E t) :
    HasTimeDerivAt (fun r ↦ F r * G r) (D * G t + F t * E) t := by
  intro m z
  simp only [map_add, Pi.add_apply, coeff_mul, Finset.sum_apply, Pi.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ ↦ (hF j.1 z).mul (hG j.2 z)

private theorem HasTimeDerivAt.C_mul {F : ℝ → Series} {D : Series} {t : ℝ} (f : ℂ → ℂ)
    (hF : HasTimeDerivAt F D t) : HasTimeDerivAt (fun r ↦ C f * F r) (C f * D) t := by
  intro m z
  simpa only [coeff_C_mul, Pi.mul_apply] using (hF m z).const_mul (f z)

private theorem HasTimeDerivAt.euler {F : ℝ → Series} {D : Series} {t : ℝ}
    (hF : HasTimeDerivAt F D t) : HasTimeDerivAt (fun r ↦ euler (F r)) (euler D) t := by
  intro m z
  simpa only [coeff_euler, Pi.mul_apply, Pi.natCast_apply] using (hF m z).const_mul (m : ℂ)

theorem transport_add (B : HamiltonPath) (a t : ℝ) (F G : entireSeries) :
    transport B a t (F + G) = transport B a t F + transport B a t G := by
  let f := fun t ↦ (transport B a t F).val
  let g := fun t ↦ (transport B a t G).val
  have hf := transport_solves B a F
  have hg := transport_solves B a G
  have hB (r : ℝ) : (B.field r : Series) ∈ entireSeries := B.entire r
  have he : SolvesTransport B a (F + G).val (fun r ↦ f r + g r) := by
    constructor
    · change f a + g a = F.val + G.val
      rw [show f a = F.val from hf.initial, show g a = G.val from hg.initial]
    · intro m r z
      have h := HasTimeDerivAt.add (F := f) (G := g) (hf.equation · r ·) (hg.equation · r ·)
      have hA := (poissonBracket ⟨B.field r, hB r⟩).map_add (transport B a r F) (transport B a r G)
      have hsum : bracket (B.field r) (f r + g r) =
          bracket (B.field r) (f r) + bracket (B.field r) (g r) := by
        simpa only [Subalgebra.coe_add, poissonBracket_apply] using congrArg Subtype.val hA
      simpa only [hsum] using h m z
  exact Subtype.ext (congrFun (transport_unique (transport_solves B a (F + G)) he) t)

theorem transport_mul (B : HamiltonPath) (a t : ℝ) (F G : entireSeries) :
    transport B a t (F * G) = transport B a t F * transport B a t G := by
  let f := fun t ↦ (transport B a t F).val
  let g := fun t ↦ (transport B a t G).val
  have hf := transport_solves B a F
  have hg := transport_solves B a G
  have he : SolvesTransport B a (F * G).val (fun r ↦ f r * g r) := by
    constructor
    · change f a * g a = F.val * G.val
      rw [show f a = F.val from hf.initial, show g a = G.val from hg.initial]
    · intro m r z
      rw [bracket_leibniz (transport B a r F).property (transport B a r G).property]
      exact HasTimeDerivAt.mul (F := f) (G := g) (hf.equation · r ·) (hg.equation · r ·) m z
  exact Subtype.ext (congrFun (transport_unique (transport_solves B a (F * G)) he) t)

set_option maxHeartbeats 800000 in
theorem transport_timeDeriv_dz (B : HamiltonPath) (a : ℝ) (F : entireSeries) (t : ℝ) :
    HasTimeDerivAt (fun r ↦ dz (transport B a r F).val)
      (dz (bracket (B.field t) (transport B a t F).val)) t := by
  let R := fun r ↦ bracket (B.field r) (transport B a r F).val
  intro m z
  let f := fun q : ℝ × ℂ ↦ coeff m (R q.1) q.2
  have hf : Continuous f := by
    let prev : Fin m → TransportRow := fun j ↦ transportRows B a F j.val
    have he : f = transportForcing B m (fun j ↦ (prev j).val) := by
      funext q
      unfold f R
      rw [coeff_bracket_forcing B (fun r ↦ (transport B a r F).val) m q.1 q.2]
      simp only [coeff_transport, prev, Prod.mk.eta]
    rw [he]
    exact transportForcing_continuous B m prev
  have hd (r : ℝ) : Differentiable ℂ (fun w : ℂ ↦ f (r, w)) := fun w ↦ by
    change DifferentiableAt ℂ (coeff m (bracket (B.field r) (transport B a r F).val)) w
    let b : entireSeries := ⟨B.field r, B.entire r⟩
    let v := transport B a r F
    have hbr : (poissonBracket b v).val = bracket (B.field r) v.val := poissonBracket_apply b v
    rw [← hbr]
    exact ((poissonBracket b v).property m w).differentiableAt
  let g := fun r : ℝ ↦ deriv (fun w : ℂ ↦ f (r, w)) z
  have hg : Continuous g := by
    have hc : Continuous (fun q : ℝ × ℂ ↦ deriv (fun w : ℂ ↦ f (q.1, w)) q.2) :=
      continuous_deriv_family (f := f) hf hd
    have hcurve : Continuous (fun r : ℝ ↦ (r, z)) := continuous_id.prodMk continuous_const
    change Continuous ((fun q : ℝ × ℂ ↦ deriv (fun w : ℂ ↦ f (q.1, w)) q.2) ∘
      fun r : ℝ ↦ (r, z))
    exact hc.comp hcurve
  have he (r : ℝ) :
      coeff m (dz (transport B a r F).val) z =
        deriv (coeff m F.val) z + ∫ w in a..r, g w := by
    rw [coeff_dz, show coeff m (transport B a r F).val =
      (fun x ↦ coeff m F.val x + ∫ w in a..r, f (w, x)) from
        funext fun x ↦ coeff_transport_eq_integral B a r F m x]
    exact ((F.property m z).differentiableAt.hasDerivAt.fun_add
      (deriv_parametricPrimitive hf hd a r z)).deriv
  simp_rw [he]
  rw [coeff_dz]
  change HasDerivAt (fun r : ℝ ↦ deriv (coeff m F.val) z + ∫ w in a..r, g w) (g t) t
  exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add _

theorem transport_poisson (B : HamiltonPath) (a t : ℝ) (F G : entireSeries) :
    transport B a t (poissonBracket F G) =
      poissonBracket (transport B a t F) (transport B a t G) := by
  let f := fun r ↦ (transport B a r F).val
  let g := fun r ↦ (transport B a r G).val
  have hf := transport_solves B a F
  have hg := transport_solves B a G
  have he : SolvesTransport B a (poissonBracket F G).val (fun r ↦ bracket (f r) (g r)) := by
    constructor
    · rw [show f a = F.val from hf.initial, show g a = G.val from hg.initial, poissonBracket_apply]
    · intro m r z
      let D := bracket (B.field r) (f r)
      let E := bracket (B.field r) (g r)
      have hF : HasTimeDerivAt f D r := fun m z ↦ hf.equation m r z
      have hG : HasTimeDerivAt g E r := fun m z ↦ hg.equation m r z
      have hDzF : HasTimeDerivAt (fun t ↦ dz (f t)) (dz D) r := transport_timeDeriv_dz B a F r
      have hDzG : HasTimeDerivAt (fun t ↦ dz (g t)) (dz E) r := transport_timeDeriv_dz B a G r
      have hD := ((hF.euler.mul hDzG).sub (hDzF.mul hG.euler)).C_mul (fun _ ↦ kappa⁻¹)
      have hj := hamiltonian_jacobi ⟨B.field r, B.entire r⟩ (transport B a r F) (transport B a r G)
      have hj' : bracket (B.field r) (bracket (f r) (g r)) = bracket D (g r) + bracket (f r) E := by
        simpa only [hamiltonianDerivation_apply, Subalgebra.coe_add] using congrArg Subtype.val hj
      rw [hj']
      refine (hD m z).congr_deriv ?_
      unfold bracket
      ring_nf
  apply Subtype.ext
  rw [poissonBracket_apply]
  exact congrFun (transport_unique (transport_solves B a (poissonBracket F G)) he) t

theorem transport_scalar (B : HamiltonPath) (a t : ℝ) (c : ℂ) :
    transport B a t (algebraMap ℂ entireSeries c) = algebraMap ℂ entireSeries c := by
  have hs : SolvesTransport B a (algebraMap ℂ entireSeries c).val
      (fun _ ↦ (algebraMap ℂ entireSeries c).val) := by
    refine ⟨rfl, fun m r z ↦ ?_⟩
    let b : entireSeries := ⟨B.field r, B.entire r⟩
    have he := (hamiltonianDerivation b).map_algebraMap c
    have hbr : bracket (B.field r) (algebraMap ℂ entireSeries c).val = 0 := by
      simpa only [hamiltonianDerivation_apply, Subalgebra.coe_zero] using congrArg Subtype.val he
    rw [hbr, map_zero, Pi.zero_apply]
    exact hasDerivAt_const _ _
  exact Subtype.ext (congrFun (transport_unique (transport_solves B a _) hs) t)

/-- Transport is an algebra automorphism, with reverse transport as its inverse. -/
def transportAlgEquiv (B : HamiltonPath) (a b : ℝ) : entireSeries ≃ₐ[ℂ] entireSeries where
  toFun := transport B a b
  invFun := transport B b a
  left_inv F := (transport_trans B a b a F).trans (transport_refl B a F)
  right_inv F := (transport_trans B b a b F).trans (transport_refl B b F)
  map_mul' := transport_mul B a b
  map_add' := transport_add B a b
  map_smul' c F := by
    rw [Algebra.smul_def, transport_mul, transport_scalar, ← Algebra.smul_def]

/-- A smooth parameter family of Hamiltonians and initial data yields smooth transport
coefficients jointly in the parameter, time and complex variable. -/
theorem contDiff_transport_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (B : P → HamiltonPath) (a : ℝ) (F : P → entireSeries)
    (hB : ∀ m : ℕ, ContDiff ℝ ∞ (fun q : (P × ℝ) × ℂ ↦ coeff m ((B q.1.1).field q.1.2) q.2))
    (hF : ∀ m : ℕ, ContDiff ℝ ∞ (fun q : P × ℂ ↦ coeff m (F q.1).val q.2)) :
    ∀ m : ℕ, ContDiff ℝ ∞ (fun q : (P × ℝ) × ℂ ↦
      coeff m (transport (B q.1.1) a q.1.2 (F q.1.1)).val q.2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let b (j : ℕ) (q : (P × ℝ) × ℂ) := coeff j ((B q.1.1).field q.1.2) q.2
    let v (j : ℕ) (q : (P × ℝ) × ℂ) := coeff j (transport (B q.1.1) a q.1.2 (F q.1.1)).val q.2
    let g (q : (P × ℝ) × ℂ) := transportForcing (B q.1.1) m
      (fun j p ↦ v j.val ((q.1.1, p.1), p.2)) (q.1.2, q.2)
    have hbd (j : ℕ) (p : P × ℝ) : Differentiable ℂ (fun w : ℂ ↦ b j (p, w)) :=
      fun z ↦ ((B p.1).entire p.2 j z).differentiableAt
    have hvd (j : ℕ) (p : P × ℝ) : Differentiable ℂ (fun w : ℂ ↦ v j (p, w)) :=
      fun z ↦ ((transport (B p.1) a p.2 (F p.1)).property j z).differentiableAt
    have hg : ContDiff ℝ ∞ g := by
      unfold g transportForcing
      refine contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_)
      have hbz := contDiff_deriv_family (f := b (m - j.val)) (hB _) (hbd _)
      have hvz := contDiff_deriv_family (f := v j.val) (ih _ j.isLt) (hvd _)
      exact ((contDiff_const.mul (hB _)).mul hvz).sub (hbz.mul (contDiff_const.mul (ih _ j.isLt)))
    let L (w : P × ℂ) (t : ℝ) := g ((w.1, t), w.2)
    have hL : ContDiff ℝ ∞ L.uncurry :=
      hg.comp (by fun_prop : ContDiff ℝ ∞ (fun q : (P × ℂ) × ℝ ↦ ((q.1.1, q.2), q.1.2)))
    have hprimitive := intervalIntegral.contDiff_parametric_primitive_of_contDiff hL a
    have hperm : ContDiff ℝ ∞ (fun q : (P × ℝ) × ℂ ↦ ((q.1.1, q.2), q.1.2)) := by fun_prop
    have hinit : ContDiff ℝ ∞ (fun q : (P × ℝ) × ℂ ↦ coeff m (F q.1.1).val q.2) :=
      (hF m).comp (by fun_prop : ContDiff ℝ ∞ (fun q : (P × ℝ) × ℂ ↦ (q.1.1, q.2)))
    have he (q : (P × ℝ) × ℂ) :
        coeff m (transport (B q.1.1) a q.1.2 (F q.1.1)).val q.2 =
          coeff m (F q.1.1).val q.2 + ∫ r in a..q.1.2, L (q.1.1, q.2) r := by
      rw [coeff_transport_eq_integral]
      congr 1
      apply intervalIntegral.integral_congr
      intro r _
      exact coeff_bracket_forcing (B q.1.1)
        (fun r ↦ (transport (B q.1.1) a r (F q.1.1)).val) m r q.2
    simp_rw [he]
    exact hinit.add (hprimitive.comp hperm)

theorem transportAlgEquiv_apply (B : HamiltonPath) (a b : ℝ) (F : entireSeries) :
    transportAlgEquiv B a b F = transport B a b F := by rfl

end FormalNeighborhoods
