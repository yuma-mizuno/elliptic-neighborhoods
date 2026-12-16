module

public import FormalNeighborhoods.Analytic.Rees.Prime
public import FormalNeighborhoods.Theta.Boundary.Reference

/-!
# The boundary of a weighted pole Rees presentation

The weighted equations and the specialization at the normal variable identify the boundary with
the theta cone. The boundary and primality properties control how the resulting equations
describe the neighborhood.
-/

public section
noncomputable section

namespace FormalNeighborhoods
open MvPolynomial

variable {d : Data} {r k : ℕ}

/-- Geometry on the punctured weighted cone. The boundary orbits are the marked
elliptic curve. Every jet above the standard boundary lift has unique coordinates
(base, normal, change of frame). This includes nilpotents of every order. -/
theorem weighted_boundary {h : Walls d} {μ : ℝ} (D : ThetaCone d r k)
    (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ)
    (hg : ∀ j, IsWeightedHomogeneous (coneWeights D.w) (G j) (D.e j))
    (h₀ : ∀ j, eval₂Hom C (Sum.elim (fun _ ↦ 0) X) (G j) = D.R j)
    (P : PoleReesPresentation h μ D.w D.x G) :
    let I := Ideal.span (Set.range G)
    let pt := fun z i ↦ D.x i z
    let scale := fun (c : ℂ) z i ↦ c ^ D.w i * pt z i
    I.IsPrime ∧ X (Sum.inl ()) ∉ I ∧ (∑ i, D.w i) = ∑ j, D.e j ∧
    (∀ y : Fin r → ℂ, y ≠ 0 → (∀ j, eval y (D.R j) = 0) →
      ∃ z c, c ≠ 0 ∧ y = scale c z) ∧
    (∀ z, pt z ≠ 0 ∧ ∀ z' c, c ≠ 0 → (pt z' = scale c z ↔
      ∃ l, z' = d.shift l z ∧ c = d.factor l z)) ∧
    ∀ (m : ℕ) (z : ℂ → ℂ) (s : Series) (y : Fin r → Series), PowerSeries.coeff 0 s = 0 →
      (∀ i, PowerSeries.coeff 0 (y i) = D.x i ∘ z) →
      let ev := eval₂Hom (algebraMap ℂ Series) (Sum.elim (fun _ ↦ s) y)
      let fiber := {p : Series × Series × Series |
        let (Z, V, u) := p
        PowerSeries.coeff 0 Z = z ∧ PowerSeries.coeff 0 V = 0 ∧ PowerSeries.coeff 0 u = 1 ∧
        (∀ l > m, PowerSeries.coeff l Z = 0 ∧ PowerSeries.coeff l V = 0 ∧ PowerSeries.coeff l u = 0) ∧
        EqBelow (m+1) s (u * V) ∧
        ∀ i, EqBelow (m+1) (y i) (u ^ D.w i * Series.pull Z V (P.lifts i))}
      fiber.Subsingleton ∧ (fiber.Nonempty ↔ ∀ j, EqBelow (m+1) (ev (G j)) 0) ∧
      ∀ Z V u, (Z, V, u) ∈ fiber → ∀ W,
        let hol := fun F : Series ↦ ∀ j ≤ m, AnalyticOnNhd ℂ (PowerSeries.coeff j F) W
        AnalyticOnNhd ℂ z W → hol s → (∀ i, hol (y i)) → hol Z ∧ hol V ∧ hol u := by
  obtain ⟨hPrime,hNormal⟩ := P.ideal_isPrime_and_normal_not_mem hg
  refine ⟨hPrime,hNormal,D.sum_generator_weights,D.exists_scaled_point,
    fun z ↦ ⟨D.point_nonzero z,D.point_fibers z⟩,?_⟩
  have he (j : Fin k) : poleNumeratorEval P.lifts (G j) = 0 :=
    (P.kernel_eq (D.e j) (G j) (hg j)).mpr (Ideal.subset_span (Set.mem_range_self j))
  exact D.boundary_jets (fun i ↦ (P.lift_spec i).2.1) (fun i ↦ (P.lift_spec i).1) hg h₀ he

end FormalNeighborhoods
