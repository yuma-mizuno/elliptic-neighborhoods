module

public import FormalNeighborhoods.Harmonic.Projection.FiniteVariation
public import FormalNeighborhoods.Harmonic.Hamilton.Family

/-! Initial-data derivatives of the Hamiltonian evolution. Each fixed transverse
degree uses a finite-dimensional space of functions of the line parameter. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set MeasureTheory
open scoped Topology ContDiff

variable {P : Type*}

/-- All coefficient functions of the parameter-dependent series have finite variation, jointly with
the indexing parameter and the base point. -/
def Varies (f : ℂ → P → Series) : Prop :=
  ∀ j, FiniteVariation (fun t (q : P × ℂ) ↦ coeff j (f t q.1) q.2)

namespace Varies

variable {Q : Type*} {f g : ℂ → P → Series}

theorem const (g : P → Series) : Varies (fun _ ↦ g) :=
  fun _ ↦ FiniteVariation.const _

theorem comp (h : Varies f) (p : Q → P) : Varies (fun t x ↦ f t (p x)) :=
  fun j ↦ (h j).comp fun q : Q × ℂ ↦ (p q.1,q.2)

theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] {f : ℂ → ι × P → Series}
    (h : Varies f) (ht : ∀ t x j z,
      Tendsto (fun i ↦ coeff j (f t (i,x)) z) l (𝓝 (coeff j (g t x) z))) : Varies g := by
  intro j
  have he := (h j).comp (fun q : ι × (P × ℂ) ↦ ((q.1,q.2.1),q.2.2))
  exact he.limit (l := l) fun t q ↦ ht t q.1 j q.2

theorem transport {B : ℂ → P → HamiltonPath} {F : ℂ → P → entireSeries}
    (hB : Varies (fun t (x : P × ℝ) ↦ (B t x.1).field x.2))
    (hF : Varies (fun t p ↦ (F t p).val)) (a b : P → ℝ) :
    Varies (fun t p ↦ (FormalNeighborhoods.transport (B t p) (a p) (b p) (F t p)).val) := by
  let G := fun t p r ↦ (FormalNeighborhoods.transport (B t p) (a p) r (F t p)).val
  suffices hh : ∀ m, FiniteVariation (fun t (q : (P × ℝ) × ℂ) ↦
      coeff m (G t q.1.1 q.1.2) q.2) from
    fun m ↦ (hh m).comp fun q : P × ℂ ↦ ((q.1,b q.1),q.2)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let U := fun t (q : (P × ℝ) × ℂ) ↦
      coeff m (bracket ((B t q.1.1).field q.1.2) (G t q.1.1 q.1.2)) q.2
    have hu : FiniteVariation U := by
      have e (j : Fin m) : FiniteVariation (fun t (q : (P × ℝ) × ℂ) ↦
          coeff j.val (G t q.1.1 q.1.2) q.2) := by
        exact ih j.val j.isLt
      unfold U
      simp_rw [coeff_bracket_forcing]
      unfold transportForcing
      apply (FiniteVariation.const _).mul
      apply FiniteVariation.sum
      intro j _
      have h := hB (m-j.val)
      have hd := h.deriv_right fun t q z ↦ ((B t q.1).entire q.2 _ z).differentiableAt
      have ed := (e j).deriv_right fun t q z ↦
        ((FormalNeighborhoods.transport (B t q.1) (a q.1) q.2 (F t q.1)).property j.val z).differentiableAt
      exact (((FiniteVariation.const _).mul h).mul ed).sub
        (hd.mul ((FiniteVariation.const _).mul (e j)))
    have hh := hu.comp fun q : ((P × ℝ) × ℂ) × ℝ ↦ ((q.1.1.1,q.2),q.1.2)
    have hi := hh.integral (fun t q ↦ continuous_transport_bracket (B t q.1.1) (a q.1.1) (F t q.1.1) m q.2)
      (fun q ↦ a q.1.1) (fun q ↦ q.1.2)
    unfold G
    simp_rw [coeff_transport_eq_integral]
    exact ((hF m).comp (fun q : (P × ℝ) × ℂ ↦ (q.1.1,q.2))).add hi

end Varies

end FormalNeighborhoods
