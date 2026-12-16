module

public import FormalNeighborhoods.Completion.Variation
public import FormalNeighborhoods.Harmonic.Hamilton.Vertical.Limit
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Finite-dimensional dependence on the parameter of a line in the space of
initial conditions. Evaluation at finitely many points computes its derivative,
including after a pointwise limit. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set MeasureTheory
open scoped Topology ContDiff

variable {α β : Type*}

/-- A parameter-dependent family is a finite sum of fixed functions with scalar factors
differentiable at zero. -/
def FiniteVariation (f : ℂ → α → ℂ) : Prop :=
  ∃ S : Submodule ℂ (ℂ → ℂ), S.FG ∧ (∀ p ∈ S, DifferentiableAt ℂ p 0) ∧
    ∀ x, (fun t ↦ f t x) ∈ S

namespace FiniteVariation

variable {f g : ℂ → α → ℂ}

theorem atom {p : ℂ → ℂ} (hp : DifferentiableAt ℂ p 0) (g : α → ℂ) :
    FiniteVariation (fun t x ↦ p t * g x) := by
  refine ⟨_,Submodule.fg_span_singleton p,?_,fun x ↦ ?_⟩
  · intro f hf
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hf
    exact hp.const_smul c
  · exact Submodule.mem_span_singleton.mpr ⟨g x,funext fun t ↦ mul_comm _ _⟩

theorem const (g : α → ℂ) : FiniteVariation (fun _ x ↦ g x) := by
  simpa only [one_mul] using atom (differentiableAt_const (1 : ℂ)) g

theorem scalar {p : ℂ → ℂ} (hp : DifferentiableAt ℂ p 0) :
    FiniteVariation (fun t (_ : α) ↦ p t) := by
  simpa only [mul_one] using atom hp (fun _ : α ↦ 1)

theorem comp (h : FiniteVariation f) (p : β → α) :
    FiniteVariation (fun t x ↦ f t (p x)) := by
  obtain ⟨S,hS,hd,hf⟩ := h
  exact ⟨S,hS,hd,fun x ↦ hf (p x)⟩

theorem add (h : FiniteVariation f) (k : FiniteVariation g) :
    FiniteVariation (fun t x ↦ f t x + g t x) := by
  obtain ⟨S,hS,hd,hf⟩ := h
  obtain ⟨T,hT,he,hg⟩ := k
  refine ⟨_,hS.sup hT,?_,fun x ↦ Submodule.mem_sup.mpr ⟨_,hf x,_,hg x,rfl⟩⟩
  intro p hp
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hp
  exact (hd a ha).add (he b hb)

theorem mul (h : FiniteVariation f) (k : FiniteVariation g) :
    FiniteVariation (fun t x ↦ f t x * g t x) := by
  obtain ⟨S,hS,hd,hf⟩ := h
  obtain ⟨T,hT,he,hg⟩ := k
  refine ⟨_,hS.mul hT,?_,fun x ↦ Submodule.mul_mem_mul (hf x) (hg x)⟩
  intro p hp
  exact Submodule.mul_induction_on hp (fun a ha b hb ↦ (hd a ha).mul (he b hb))
    fun _ _ h₁ h₂ ↦ h₁.add h₂

theorem sub (h : FiniteVariation f) (k : FiniteVariation g) :
    FiniteVariation (fun t x ↦ f t x - g t x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add ((const (fun _ ↦ -1)).mul k)

theorem sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → α → ℂ)
    (h : ∀ i ∈ s, FiniteVariation (F i)) :
    FiniteVariation (fun t x ↦ ∑ i ∈ s, F i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (fun _ : α ↦ 0)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

theorem diff (h : FiniteVariation f) (x : α) : DifferentiableAt ℂ (fun t ↦ f t x) 0 := by
  obtain ⟨_,_,hd,hf⟩ := h
  exact hd _ (hf x)

theorem evaluation (S : Submodule ℂ (ℂ → ℂ)) (hS : S.FG) (L : S →ₗ[ℂ] ℂ) :
    ∃ (s : Finset ℂ) (c : ℂ → ℂ), ∀ p : S, L p = ∑ t ∈ s, c t * p.val t := by
  have := (Submodule.fg_iff_finiteDimensional S).mp hS
  let E := fun t : ℂ ↦ (LinearMap.proj (R := ℂ) (φ := fun _ : ℂ ↦ ℂ) t).comp S.subtype
  have h : L ∈ Submodule.span ℂ (range E) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro p hp
    have e : p = 0 := Subtype.ext (funext fun t ↦
      show E t p = 0 from (iInf_le (fun u ↦ (E u).ker) t : _ ≤ (E t).ker) hp)
    rw [e]
    exact Submodule.zero_mem _
  obtain ⟨c,he⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  refine ⟨c.support,c,fun p ↦ ?_⟩
  rw [← he,Finsupp.sum,LinearMap.sum_apply]
  rfl

theorem derivative_samples (h : FiniteVariation f) :
    ∃ (s : Finset ℂ) (c : ℂ → ℂ), ∀ x, deriv (fun t ↦ f t x) 0 = ∑ t ∈ s, c t * f t x := by
  obtain ⟨S,hS,hd,hf⟩ := h
  let L : S →ₗ[ℂ] ℂ := {
    toFun p := deriv p.val 0
    map_add' p q := deriv_add (hd _ p.property) (hd _ q.property)
    map_smul' c p := (hd _ p.property).hasDerivAt.const_smul c |>.deriv }
  obtain ⟨s,c,e⟩ := evaluation S hS L
  exact ⟨s,c,fun x ↦ e ⟨_,hf x⟩⟩

theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] {f : ℂ → ι × α → ℂ}
    (h : FiniteVariation f) {g : ℂ → α → ℂ}
    (ht : ∀ t x, Tendsto (fun i ↦ f t (i,x)) l (𝓝 (g t x))) : FiniteVariation g := by
  obtain ⟨S,hS,hd,hf⟩ := h
  have := (Submodule.fg_iff_finiteDimensional S).mp hS
  refine ⟨S,hS,hd,fun x ↦ ?_⟩
  exact S.isClosed_of_finiteDimensional.mem_of_tendsto
    (f := fun i t ↦ f t (i,x)) (tendsto_pi_nhds.mpr fun t ↦ ht t x)
    (Eventually.of_forall fun i ↦ hf (i,x))

theorem deriv_right {f : ℂ → α × ℂ → ℂ} (h : FiniteVariation f)
    (hd : ∀ t x, Differentiable ℂ (fun z ↦ f t (x,z))) :
    FiniteVariation (fun t (w : α × ℂ) ↦ deriv (fun z ↦ f t (w.1,z)) w.2) := by
  let q := fun p : ℂ × (α × ℂ) ↦ (p.2.1,p.2.2+p.1)
  have he := (const (fun p : ℂ × (α × ℂ) ↦ p.1⁻¹)).mul
    ((h.comp q).sub (h.comp Prod.snd))
  exact he.limit (l := 𝓝[≠] (0 : ℂ)) fun t x ↦
    hasDerivAt_iff_tendsto_slope_zero.mp ((hd t x.1 x.2).hasDerivAt)

theorem integral {f : ℂ → α × ℝ → ℂ} (h : FiniteVariation f)
    (hc : ∀ t x, Continuous (fun r ↦ f t (x,r))) (a b : α → ℝ) :
    FiniteVariation (fun t x ↦ ∫ r in a x..b x, f t (x,r)) := by
  obtain ⟨S,hS,hd,hf⟩ := h
  have := (Submodule.fg_iff_finiteDimensional S).mp hS
  refine ⟨S,hS,hd,fun x ↦ ?_⟩
  let B := Module.finBasis ℂ S
  let u := fun r : ℝ ↦ (⟨_,hf (x,r)⟩ : S)
  let c := fun j r ↦ B.coord j (u r)
  have hu (j) : Continuous (c j) := by
    obtain ⟨s,w,e⟩ := evaluation S hS (B.coord j)
    simp only [c,e]
    exact continuous_finsetSum _ fun t _ ↦ (hc t x).const_mul _
  have eq (t : ℂ) (r : ℝ) : f t (x,r) = ∑ j, c j r * (B j).val t := by
    have e := congrArg (fun p : S ↦ p.val t) (B.sum_repr (u r)).symm
    simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul,c,Module.Basis.coord_apply] using! e
  let p : S := ∑ j, (∫ r in a x..b x, c j r) • B j
  suffices hh : (fun t ↦ ∫ r in a x..b x, f t (x,r)) = p.val by rw [hh]; exact p.property
  funext t
  simp_rw [eq]
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦
    ((hu j).mul_const _).intervalIntegrable _ _)]
  simp only [p, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul,intervalIntegral.integral_mul_const]

theorem of_line {d : Data} {f : Walls d → ℂ → ℂ} (hf : Separated d f)
    (h ξ : Walls d) : FiniteVariation (fun t u ↦ f (h+t • ξ) u) := by
  induction hf with
  | @term p g hp _ =>
    obtain ⟨L,hL⟩ := hp.line h
    exact atom (hL ξ).differentiableAt g
  | add _ _ ih ih' => exact ih.add ih'

/-- The finite-variation families form a subalgebra of the algebra of functions of the parameter and
the base. -/
def algebra (α : Type*) : Subalgebra ℂ (ℂ × α → ℂ) where
  carrier := {f | FiniteVariation (fun t x ↦ f (t,x))}
  algebraMap_mem' c := const (fun _ ↦ c)
  add_mem' hf hg := FiniteVariation.add hf hg
  mul_mem' hf hg := FiniteVariation.mul hf hg

end FiniteVariation

end FormalNeighborhoods
