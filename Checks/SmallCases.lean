module

import Solution.FormalNeighborhoods
import FormalNeighborhoods.Analytic.Read
import FormalNeighborhoods.Formal.PullPerturbation

/-!
# Low-order checks for the formal neighborhoods roadmap

The checks use arbitrary wall data and periods. In particular, the
comparison of the two first thickenings uses the analytic structure sheaf.
-/

noncomputable section
namespace FormalNeighborhoods.Checks
open PowerSeries CategoryTheory Analytic

variable {d : Data} (h : Walls d) (μ : ℝ)

/-- No positive leading map occurs at height zero. -/
example (F : Series) (hF : IsPolarClass h μ 0 F) :
    ∃ U, IsPoleNumerator h μ 0 U ∧ EqBelow 1 U F :=
  (truncation_onto_iff h μ 0).mpr (fun j hj hj' ↦ by omega) F hF

example : (∀ F, IsPolarClass h μ 1 F → ∃ U, IsPoleNumerator h μ 1 U ∧ EqBelow 2 U F) ↔
    LiftsAt h μ 1 := by
  rw [truncation_onto_iff]
  exact ⟨fun hL ↦ hL 1 (by decide) le_rfl,fun hL j hj hj' ↦ by
    obtain rfl : j = 1 := by omega
    exact hL⟩

example : completion (d := d) 0 = 0 := completion_zero d

example (u : ℂ) (hu : u.im < 0) : completion h u 1 = h 1 :=
  funext fun k ↦ (completion_spec h).one k u hu

example (a : ℕ) {ss : List ℚ} (hs : IsSlopeList d μ (a+a) ss)
    {F : Series} (hF : IsPolarClass h μ a F) : polarPair h a a ss F F = 0 := by
  have he := polarPair_skew h μ a a hs hF hF
  linear_combination he / 2

/-- A scalar in the second input acts by scalar multiplication in every degree. -/
example (a : ℕ) (α : ThetaProduct d.n a 0) (hα : IsProjectedProduct (IsStandardLift h μ) α)
    (x : ThetaVector d.n a) (c : ℂ) :
    ∃ y : ThetaVector d.n 0, y.1 = c ∧ α x y = c • x := by
  have hC : IsPoleNumerator h μ 0 (C fun _ ↦ c) := by
    refine ⟨?_,?_,fun M ss _ ↦ ?_⟩
    · intro j z
      rw [coeff_C]
      split_ifs <;> exact analyticAt_const
    · intro j z
      rw [coeff_C]
      split_ifs <;> rfl
    · rw [poleStandardStep_scalar]
  obtain ⟨y,hy⟩ := hC.standard
  obtain ⟨F,hF,_⟩ := hα.1 a (by omega) x
  refine ⟨y,?_,?_⟩
  · obtain ⟨ss,hs⟩ := exists_isSlopeList d μ 0
    rw [(hy.2 ss hs).1,transverseCT,coeff_zero_C]
    simp
  · have hL := hα.2 _ _ _ _ hF hy
    have e : F * C (fun _ ↦ c) = c • F := by
      ext j z
      simp [coeff_mul_C,mul_comm]
    rw [e] at hL
    exact hL.unique_vector (hF.smul c)

/-- The change z ↦ z + v fixes every point of the axis, yet its map on
the first thickening differs from the identity. -/
example : ∃ f : formalPlane ⟶ formalPlane, HasCoordinates f (Series.base + X) X ∧
    (∀ m x, ((f.app m).hom.left.base x).down.val.1 = x.down.val.1) ∧
    f.app 1 ≠ (𝟙 formalPlane : formalPlane ⟶ formalPlane).app 1 := by
  have hf := axisMorphism_hasCoordinates (Entire.base.add Entire.X) Entire.X (by simp)
  refine ⟨_,hf,fun m x ↦ ?_,fun hEq ↦ ?_⟩
  · rw [hf.base_apply]
    simp [Series.base]
  · obtain ⟨u,he,ef⟩ := hf 1
    obtain ⟨v,he',eg⟩ := HasCoordinates.identity 1
    have e₁ := congrArg (fun f : formalPlane.obj 1 ⟶ formalPlane.obj 1 ↦ f.hom) hEq
    have q := read_top u v he he' (ef.symm.trans (e₁.trans eg)) Prod.fst (fun _ ↦ analyticAt_fst) 0
    have e := ((polynomialAt_represents 1 (Series.base+X) 0).symm.trans
      (q.trans (polynomialAt_represents 1 Series.base 0))) 1 (by decide)
    simp [Series.base] at e

/-- The subleading coefficient of a simple pole changes by the derivative
of its leading term under the same change of base coordinate. -/
example (F : Series) (z : ℂ) :
    coeff 1 (Series.pull (Series.base+X) X F) z - coeff 1 (Series.pull Series.base X F) z =
      deriv (coeff 0 F) z := by
  have e := Series.coeff_pull_linear_update (Z := Series.base) (Z' := Series.base+X)
    (V := X) (V' := X) (F := F) (m := 1) (by decide)
    (fun j hj ↦ by rw [show j = 0 by omega]; simp) (fun _ _ ↦ rfl) (by simp) z
  simpa [Series.base,coeff_C] using e

/-- On the second thickening, the numerator z² of a simple pole pulls
back to z² + 2z v + v². After division by v the last term is still visible. -/
example (z : ℂ) :
    let F := Series.pull (Series.base+X) X (Series.base * Series.base)
    coeff 0 F z = z^2 ∧ coeff 1 F z = 2*z ∧ coeff 2 F z = 1 := by
  have he := Series.pull_mul_at (Z := Series.base+X) (V := X) (F := Series.base)
    (G := Series.base) (z := z) (by simp) (fun j ↦ Entire.base j _) (fun j ↦ Entire.base j _)
  rw [Series.pull_base_eq] at he
  dsimp only
  rw [he 0,he 1,he 2,Series.base,add_mul,mul_add,mul_add,← map_mul]
  simp [coeff_C,coeff_X,coeff_mul_C,pow_two,two_mul]

/-- The classification input supplies enough data to construct adapted coordinates
on its cover, without choosing a density or an automorphism in advance. -/
example (A : MarkedNeighborhood d) :
    ∃ (P : Cylinder d A.Y) (c : ℂ → ℂ),
      P.e = A.e ∧ P.IsMarking c ∧ A.normal = P.normalJet c ∧
      ∃! L : formalPlane ≅ formalPlane, ∃ u R : Series,
        P.G.IsVolume u ∧ coeff 0 u = 1 ∧ coeff 0 R = c ∧ PeriodicSeries R ∧
        euler R = (u - 1) * R ∧ HasCoordinates L.hom Series.base (X * R) := by
  obtain ⟨P, c, he, hc, hn, hvol⟩ := A.adapted
  exact ⟨P, c, he, hc, hn, hc.existsUnique_adaptedIso hvol⟩

/-- Unit density needs only the prescribed linear change of normal coordinate. -/
example (c : ℂ → ℂ) : (adaptedChart 1 c).R = C c := by
  symm
  apply adaptedChart_unique (by simp) (coeff_zero_C c)
  rw [ChartMap.logJac_base_iff]
  simp [euler]

/-- A nonvanishing leading multiplier forces the density to have residue one. -/
example {u : Series} {c : ℂ → ℂ} (hc : ∀ z, c z ≠ 0)
    (h : ∃ B : ChartMap, B.Z = Series.base ∧ coeff 0 B.R = c ∧ B.logJac = u * B.R) :
    coeff 0 u = 1 := by
  obtain ⟨⟨Z, R⟩, rfl, hr, hJ⟩ := h
  have he := (ChartMap.logJac_base_iff u R).mp hJ
  have hev := congrArg (coeff 0) he
  change coeff 0 R = c at hr
  simp only [coeff_euler, coeff_zero_eq_constantCoeff_apply, map_mul, map_sub, map_one] at hev
  simp only [← coeff_zero_eq_constantCoeff_apply, hr] at hev
  funext z
  have e := congrFun hev z
  simp only [Nat.cast_zero, zero_mul, Pi.zero_apply, Pi.mul_apply, Pi.sub_apply] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right (hc z))

end FormalNeighborhoods.Checks
