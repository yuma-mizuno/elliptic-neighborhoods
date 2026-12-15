module

public import EllipticNeighborhoods.Hamilton.StrictTransport
public import EllipticNeighborhoods.Geometry.HarmonicTransfer
public import EllipticNeighborhoods.Geometry.ShrinkInvariant
public import EllipticNeighborhoods.Walls.NormalWalls
public import EllipticNeighborhoods.Theta.Dual
public import EllipticNeighborhoods.Completion.Solution

/-! The two transported coordinate images and their descent to the marked surface. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Set
open scoped Topology ContDiff ComplexConjugate

variable {d : Data} {h : Walls d} {H : ℂ → Walls d} {b : ℝ} {m : ℕ}

theorem poisson_normal_base : poissonBracket entireNormal entireBase =
    (kappa⁻¹ : ℂ) • entireNormal := by
  apply Subtype.ext
  rw [poissonBracket_apply,Subalgebra.coe_smul,Algebra.smul_def,PowerSeries.algebraMap_apply]
  change bracket X Series.base = C (fun _ ↦ kappa⁻¹) * X
  have hb : dz Series.base = 1 := Series.Axis.horizontal_base
  have hx : dz (X : Series) = 0 := Series.Axis.horizontal_X
  rw [bracket, hb, hx, euler,derivative_X,mul_one,mul_one,zero_mul,sub_zero]

theorem normal_order : EqBelow 1 entireNormal.val 0 := by
  intro j hj
  rw [show j = 0 by omega, map_zero]
  exact coeff_zero_X

theorem vertical_normal_bracket (hH : IsCompletion h H) (hs : Irrational b) (y : ℝ) :
    let V := verticalLimit (gaussian_smallTail hH hs) y
    poissonBracket (V entireNormal) (V entireBase) = (kappa⁻¹ : ℂ) • V entireNormal := by
  intro V
  unfold V
  rw [← verticalLimit_poisson,poisson_normal_base]
  exact map_smul (verticalHom (gaussian_smallTail hH hs) y) _ _

theorem strictTransport_deckZ (hH : IsCompletion h H) (hs : Irrational b) {ss : List ℚ}
    (hss : IsSlopeList d (-b*d.n) m ss) (a : ℤ) (n : ℕ) :
    EqBelow (m+1) (deckPull d (a,n) (strictTransport hH hs entireBase))
      (Series.pull (strictTransport hH hs entireBase) (strictTransport hH hs entireNormal)
        ((standardStep h ss)^[n] (Series.base + C (fun _ ↦ (a : ℂ))))) := by
  let G := entireBase + algebraMap ℂ entireSeries (a : ℂ)
  have he : G.val = Series.base + C (fun _ ↦ (a : ℂ)) := by
    unfold G
    rw [Subalgebra.coe_add,Subalgebra.coe_algebraMap,PowerSeries.algebraMap_apply]
    rfl
  rw [← he]
  exact strictTransport_lattice hH hs hss a n entireBase G ((deckPull_int_base d a).trans he.symm)

theorem strictTransport_deckT (hH : IsCompletion h H) (hs : Irrational b) {ss : List ℚ}
    (hss : IsSlopeList d (-b*d.n) m ss) (a : ℤ) (n : ℕ) :
    EqBelow (m+1) (deckPull d (a,n) (strictTransport hH hs entireNormal))
      (Series.pull (strictTransport hH hs entireBase) (strictTransport hH hs entireNormal)
        ((standardStep h ss)^[n] X)) := by
  apply strictTransport_lattice hH hs hss a n entireNormal entireNormal
  ext j z
  rw [coeff_deckPull_int]
  change coeff j (X : Series) _ = coeff j (X : Series) _
  rw [coeff_X]
  split <;> rfl

theorem strictTransport_apply (hH : IsCompletion h H) (hs : Irrational b) (F : entireSeries) :
    strictTransport hH hs F = strictRead d (H (conj d.τ))
      (fun r ↦ transport ((gaussianRectangle d hH).horizontalPath (realDepth d)) b r
        (verticalLimit (gaussian_smallTail hH hs) (realDepth d) F)) := by
  apply evaluateSeries_ext
  intro z
  rw [strictTransport_eval,standardTransport_apply,evaluateSeries_strictRead]

def standardDataOfTransport (hH : IsCompletion h H) (hs : Irrational b)
    {A : Global d} (ha : readGlobal A = thetaPotential (H (conj d.τ)))
    (smooth : ∀ F : entireSeries, ∀ j, ContDiff ℝ ∞ (coeff j (strictTransport hH hs F)))
    (kernel : ∀ F : entireSeries, kernelOp d (thetaPotential (H (conj d.τ)))
      (strictTransport hH hs F) = 0)
    (form : PreservesForm d (thetaPotential (H (conj d.τ))) (strictTransport hH hs entireBase)
      (Series.tail (strictTransport hH hs entireNormal)) 1 univ) :
    HarmonicStandardData A h (-b*d.n) where
  Z := strictTransport hH hs entireBase
  T := strictTransport hH hs entireNormal
  smoothZ := smooth _
  smoothT := smooth _
  base z := by
    rw [strictTransport_zero]
    change coeff 0 (C (R := ℂ → ℂ) id) z = z
    rw [coeff_zero_C]
    rfl
  normal_zero := (strictTransport_zero _ _ _).trans coeff_zero_X
  normal_one := (strictTransport_one _ _ _ normal_order).trans (coeff_one_X)
  kernelZ := by rw [ha]; exact kernel _
  kernelT := by rw [ha]; exact kernel _
  form := by rwa [ha]
  deckZ := fun _ _ he ↦ strictTransport_deckZ hH hs he
  deckT := fun _ _ he ↦ strictTransport_deckT hH hs he

theorem realization_of_standardData
    (construct : ∀ {d : Data} (h : Walls d) {b : ℝ}, Irrational b →
      ∀ {A : Global d}, readGlobal A = thetaPotential (completion h (conj d.τ)) →
        Nonempty (HarmonicStandardData A h (-b*d.n))) : HarmonicRealization := by
  intro d g
  obtain ⟨Ω,hΩ,u⟩ := existsUnique_normalized g
  refine ⟨patch_cover g.S,Ω,hΩ,u,?_⟩
  obtain ⟨h,hh⟩ := (existsUnique_normalWalls hΩ).exists
  obtain ⟨A,hA⟩ := (existsUnique_thetaPotential_global (completion h (conj d.τ))).exists
  obtain ⟨b,hb,_⟩ := exists_irrational_btwn (show (0:ℝ) < 1 by norm_num)
  obtain ⟨B,hB⟩ := (hh (-b*d.n)).1
  obtain ⟨c⟩ := construct h hb hA
  have hn : Series.nabla d (readGlobal A) = 0 := by rw [hA,nabla_thetaPotential]
  have hp : coeff 0 (readGlobal A) = 0 := by rw [hA,coeff_zero_thetaPotential]
  exact ⟨h,_,hh,(c.toChartData hB hn).isHarmonic hp hn,(hasFormula_iff _ _).mpr hA⟩

end EllipticNeighborhoods
