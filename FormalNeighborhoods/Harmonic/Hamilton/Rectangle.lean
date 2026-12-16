module

public import FormalNeighborhoods.Harmonic.Hamilton.Transport
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Commutation of transport around a rectangle for smooth flat families. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter
open scoped ContDiff

/-- The pair of real horizontal and vertical parameters of a Hamiltonian rectangle. -/
abbrev RectangleParameter := ℝ × ℝ
/-- A coefficient series depending on a pair of real rectangle parameters. -/
abbrev RectangleSeries := RectangleParameter → Series

/-- Joint real smoothness of every coefficient in the rectangle parameters and the complex base
point. -/
def SmoothRectangleSeries (F : RectangleSeries) : Prop :=
  ∀ m : ℕ, ContDiff ℝ ∞ (fun q : RectangleParameter × ℂ ↦ coeff m (F q.1) q.2)

/-- Take a parameter derivative at fixed base and transverse coordinates. -/
def rectangleDirection (v : RectangleParameter) (F : RectangleSeries) (p : RectangleParameter) : Series :=
  PowerSeries.mk fun m z ↦
    fderiv ℝ (fun q : RectangleParameter × ℂ ↦ coeff m (F q.1) q.2) (p, z) (v, 0)

theorem coeff_rectangleDirection (v : RectangleParameter) (F : RectangleSeries)
    (p : RectangleParameter) (m : ℕ) (z : ℂ) :
    coeff m (rectangleDirection v F p) z =
      fderiv ℝ (fun q : RectangleParameter × ℂ ↦ coeff m (F q.1) q.2) (p, z) (v, 0) :=
  congrFun (coeff_mk m _) z

private theorem SmoothRectangleSeries.direction {F : RectangleSeries} (hF : SmoothRectangleSeries F)
    (v : RectangleParameter) : SmoothRectangleSeries (rectangleDirection v F) := by
  intro m
  simp only [coeff_rectangleDirection]
  have hg : ContDiff ℝ ∞ (fderiv ℝ (fun q : RectangleParameter × ℂ ↦ coeff m (F q.1) q.2)) :=
    (hF m).fderiv_right (by simp)
  exact hg.clm_apply contDiff_const

private theorem entire_rectangleDirection {F : RectangleSeries} (hF : SmoothRectangleSeries F)
    (h : ∀ p, Entire (F p)) (v p : RectangleParameter) : Entire (rectangleDirection v F p) := by
  intro m z
  have he : coeff m (rectangleDirection v F p) = fun z ↦
      fderiv ℝ (fun q : RectangleParameter × ℂ ↦ coeff m (F q.1) q.2) (p, z) (v, 0) :=
    funext (coeff_rectangleDirection v F p m)
  rw [he]
  exact (differentiable_family_direction (hF m)
    (fun p z ↦ (h p m z).differentiableAt) p v).analyticAt z

private theorem hasDerivAt_rectangleDirection {F : RectangleSeries} (hF : SmoothRectangleSeries F)
    (v p : RectangleParameter) (m : ℕ) (z : ℂ) :
    HasDerivAt (fun r : ℝ ↦ coeff m (F (p + r • v)) z) (coeff m (rectangleDirection v F p) z) 0 := by
  have hLine : HasDerivAt (fun r : ℝ ↦ (p + r • v, z)) (v, (0 : ℂ)) 0 := by
    have h := (ContinuousLinearMap.toSpanSingleton ℝ (v, (0 : ℂ))).hasDerivAt (x := (0 : ℝ))
    have hh := h.const_add (p, z)
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, Prod.smul_mk, Prod.mk_add_mk,
      smul_zero, one_smul, add_zero] using hh
  have h := ((hF m).differentiable (by simp) (p, z)).hasFDerivAt
  rw [coeff_rectangleDirection]
  have hcomp := h.comp_hasDerivAt_of_eq 0 hLine (by simp)
  exact hcomp

theorem hasDerivAt_rectangleLeft {F : RectangleSeries} (hF : SmoothRectangleSeries F)
    (s t : ℝ) (m : ℕ) (z : ℂ) :
    HasDerivAt (fun r : ℝ ↦ coeff m (F (r,t)) z)
      (coeff m (rectangleDirection (1,0) F (s,t)) z) s := by
  have h := (hasDerivAt_rectangleDirection hF (1,0) (s,t) m z).scomp_of_eq s
    ((hasDerivAt_id s).sub_const s) (by simp)
  have he (r : ℝ) : (s,t) + (r - s) • (1,0) = (r,t) := by
    simp [Prod.smul_mk, Prod.mk_add_mk]
  change HasDerivAt (fun r : ℝ ↦ coeff m (F ((s,t) + (r-s) • (1,0))) z) _ s at h
  simpa only [he, one_smul] using h

theorem hasDerivAt_rectangleRight {F : RectangleSeries} (hF : SmoothRectangleSeries F)
    (s t : ℝ) (m : ℕ) (z : ℂ) :
    HasDerivAt (fun r : ℝ ↦ coeff m (F (s,r)) z)
      (coeff m (rectangleDirection (0,1) F (s,t)) z) t := by
  have h := (hasDerivAt_rectangleDirection hF (0,1) (s,t) m z).scomp_of_eq t
    ((hasDerivAt_id t).sub_const t) (by simp)
  have he (r : ℝ) : (s,t) + (r - t) • (0,1) = (s,r) := by
    simp [Prod.smul_mk, Prod.mk_add_mk]
  change HasDerivAt (fun r : ℝ ↦ coeff m (F ((s,t) + (r-t) • (0,1))) z) _ t at h
  simpa only [he, one_smul] using h

private theorem rectangleDirection_comm (F : RectangleSeries) (hF : SmoothRectangleSeries F)
    (u v p : RectangleParameter) :
    rectangleDirection u (rectangleDirection v F) p =
      rectangleDirection v (rectangleDirection u F) p := by
  ext m z
  simp only [coeff_rectangleDirection]
  simp_rw [Prod.mk.eta]
  exact fderiv_direction_comm (hF m) (p,z) (v,0) (u,0)

private theorem rectangleDirection_sub {F G : RectangleSeries}
    (hF : SmoothRectangleSeries F) (hG : SmoothRectangleSeries G) (v p : RectangleParameter) :
    rectangleDirection v (fun q ↦ F q - G q) p =
      rectangleDirection v F p - rectangleDirection v G p := by
  ext m z
  simp only [coeff_rectangleDirection, map_sub, Pi.sub_apply]
  rw [fderiv_fun_sub ((hF m).differentiable (by simp) _) ((hG m).differentiable (by simp) _)]
  rfl

private theorem rectangleDirection_mul {F G : RectangleSeries}
    (hF : SmoothRectangleSeries F) (hG : SmoothRectangleSeries G) (v p : RectangleParameter) :
    rectangleDirection v (fun q ↦ F q * G q) p =
      rectangleDirection v F p * G p + F p * rectangleDirection v G p := by
  ext m z
  simp only [coeff_rectangleDirection, map_add, Pi.add_apply, coeff_mul, Finset.sum_apply, Pi.mul_apply,
    ← Finset.sum_add_distrib]
  rw [fderiv_fun_sum fun j _ ↦ ((hF j.1).differentiable (by simp) _).mul ((hG j.2).differentiable (by simp) _),
    sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fderiv_fun_mul ((hF j.1).differentiable (by simp) _) ((hG j.2).differentiable (by simp) _)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem rectangleDirection_euler {F : RectangleSeries} (hF : SmoothRectangleSeries F)
    (v p : RectangleParameter) :
    rectangleDirection v (fun q ↦ euler (F q)) p = euler (rectangleDirection v F p) := by
  ext m z
  simp only [coeff_rectangleDirection, coeff_euler, Pi.mul_apply, Pi.natCast_apply]
  rw [fderiv_const_mul ((hF m).differentiable (by simp) _) (m : ℂ)]
  rfl

private theorem rectangleDirection_C_mul {F : RectangleSeries} (hF : SmoothRectangleSeries F)
    (c : ℂ → ℂ) (v p : RectangleParameter) (hc : ContDiff ℝ ∞ c) :
    rectangleDirection v (fun q ↦ C c * F q) p = C c * rectangleDirection v F p := by
  ext m z
  simp only [coeff_rectangleDirection, coeff_C_mul, Pi.mul_apply]
  have hF' := (hF m).differentiable (by simp) (p,z)
  have hc' : ContDiff ℝ ∞ (fun q : RectangleParameter × ℂ ↦ c q.2) := hc.comp contDiff_snd
  rw [fderiv_fun_mul (hc'.differentiable (by simp) _) hF']
  have hz : fderiv ℝ (fun q : RectangleParameter × ℂ ↦ c q.2) (p,z) (v,0) = 0 := by
    change fderiv ℝ (c ∘ Prod.snd) (p,z) (v,0) = 0
    rw [fderiv_comp _ (hc.differentiable (by simp) z) differentiable_snd.differentiableAt]
    simp [fderiv_snd]
  simp [hz, smul_eq_mul]

private theorem SmoothRectangleSeries.dz {F : RectangleSeries} (hF : SmoothRectangleSeries F)
    (hh : ∀ p, Entire (F p)) : SmoothRectangleSeries (fun p ↦ dz (F p)) := by
  intro m
  simp only [coeff_dz]
  exact contDiff_deriv_family (hF m) (fun p z ↦ (hh p m z).differentiableAt)

private theorem SmoothRectangleSeries.euler {F : RectangleSeries} (hF : SmoothRectangleSeries F) :
    SmoothRectangleSeries (fun p ↦ euler (F p)) := by
  intro m
  simp only [coeff_euler, Pi.mul_apply, Pi.natCast_apply]
  exact contDiff_const.mul (hF m)

private theorem SmoothRectangleSeries.mul {F G : RectangleSeries}
    (hF : SmoothRectangleSeries F) (hG : SmoothRectangleSeries G) :
    SmoothRectangleSeries (fun p ↦ F p * G p) := by
  intro m
  simp only [coeff_mul, Finset.sum_apply, Pi.mul_apply]
  exact ContDiff.sum fun j _ ↦ (hF j.1).mul (hG j.2)

private theorem SmoothRectangleSeries.sub {F G : RectangleSeries}
    (hF : SmoothRectangleSeries F) (hG : SmoothRectangleSeries G) :
    SmoothRectangleSeries (fun p ↦ F p - G p) := by
  intro m
  simp only [map_sub, Pi.sub_apply]
  exact (hF m).sub (hG m)

private theorem SmoothRectangleSeries.bracket {F G : RectangleSeries}
    (hF : SmoothRectangleSeries F) (hG : SmoothRectangleSeries G)
    (hH : ∀ p, Entire (F p)) (hK : ∀ p, Entire (G p)) :
    SmoothRectangleSeries (fun p ↦ bracket (F p) (G p)) := by
  intro m
  simp only [FormalNeighborhoods.bracket, coeff_C_mul, Pi.mul_apply]
  exact contDiff_const.mul (((hF.euler.mul (hG.dz hK)).sub
    ((hF.dz hH).mul hG.euler)) m)

private theorem rectangleDirection_dz {F : RectangleSeries} (hF : SmoothRectangleSeries F)
    (hh : ∀ p, Entire (F p)) (v p : RectangleParameter) :
    rectangleDirection v (fun q ↦ dz (F q)) p = dz (rectangleDirection v F p) := by
  ext m z
  let f := fun q : RectangleParameter × ℂ ↦ coeff m (F q.1) q.2
  have hf : ContDiff ℝ ∞ f := hF m
  have hd (q : RectangleParameter) : Differentiable ℂ (fun z : ℂ ↦ f (q,z)) :=
    fun z ↦ (hh q m z).differentiableAt
  have he (q : RectangleParameter × ℂ) : deriv (fun z : ℂ ↦ f (q.1,z)) q.2 =
      fderiv ℝ f q (0,1) := by
    rw [← fderiv_family_right (hf.differentiable (by simp) q),
      real_fderiv_of_holomorphic (hd q.1 q.2), one_mul]
  have he' (z : ℂ) : deriv (fun w : ℂ ↦ fderiv ℝ f (p,w) (v,0)) z =
      fderiv ℝ (fun q ↦ fderiv ℝ f q (v,0)) (p,z) (0,1) := by
    have hg : ContDiff ℝ ∞ (fun q ↦ fderiv ℝ f q (v,0)) :=
      (hf.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const
    rw [← fderiv_family_right (hg.differentiable (by simp) (p,z)),
      real_fderiv_of_holomorphic (differentiable_family_direction hf hd p v z), one_mul]
  simp only [coeff_rectangleDirection, coeff_dz]
  rw [show coeff m (rectangleDirection v F p) = (fun w : ℂ ↦ fderiv ℝ f (p,w) (v,0)) from
    funext (coeff_rectangleDirection v F p m)]
  change fderiv ℝ (fun q : RectangleParameter × ℂ ↦ deriv (fun w : ℂ ↦ f (q.1,w)) q.2) (p,z) (v,0) =
    deriv (fun w : ℂ ↦ fderiv ℝ f (p,w) (v,0)) z
  simp_rw [he, he']
  exact fderiv_direction_comm hf (p,z) (0,1) (v,0)

private theorem rectangleDirection_bracket {F G : RectangleSeries}
    (hF : SmoothRectangleSeries F) (hG : SmoothRectangleSeries G)
    (hH : ∀ p, Entire (F p)) (hK : ∀ p, Entire (G p)) (v p : RectangleParameter) :
    rectangleDirection v (fun q ↦ bracket (F q) (G q)) p =
      bracket (rectangleDirection v F p) (G p) + bracket (F p) (rectangleDirection v G p) := by
  unfold bracket
  rw [rectangleDirection_C_mul ((hF.euler.mul (hG.dz hK)).sub ((hF.dz hH).mul hG.euler))
    _ _ _ contDiff_const,
    rectangleDirection_sub (hF.euler.mul (hG.dz hK)) ((hF.dz hH).mul hG.euler),
    rectangleDirection_mul hF.euler (hG.dz hK), rectangleDirection_mul (hF.dz hH) hG.euler,
    rectangleDirection_euler hF, rectangleDirection_euler hG,
    rectangleDirection_dz hF hH, rectangleDirection_dz hG hK]
  ring

/-- Two smooth, entire Hamiltonian paths on a real rectangle, with their curvature in the
orientation used by horizontal-then-vertical transport. -/
structure HamiltonRectangle where
  horizontal : RectangleSeries
  vertical : RectangleSeries
  horizontal_smooth : SmoothRectangleSeries horizontal
  vertical_smooth : SmoothRectangleSeries vertical
  horizontal_entire : ∀ p, Entire (horizontal p)
  vertical_entire : ∀ p, Entire (vertical p)
  horizontal_positive : ∀ p, coeff 0 (horizontal p) = 0
  vertical_positive : ∀ p, coeff 0 (vertical p) = 0
  curvature : ∀ p, rectangleDirection (0,1) horizontal p - rectangleDirection (1,0) vertical p +
    bracket (horizontal p) (vertical p) = 0

/-- The horizontal Hamiltonian path at a fixed vertical parameter. -/
def HamiltonRectangle.horizontalPath (R : HamiltonRectangle) (t : ℝ) : HamiltonPath where
  field s := R.horizontal (s,t)
  positive s := R.horizontal_positive (s,t)
  entire s := R.horizontal_entire (s,t)
  continuous m := ((R.horizontal_smooth m).comp
    (by fun_prop : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ ((q.1,t),q.2)))).continuous

/-- The vertical Hamiltonian path at a fixed horizontal parameter. -/
def HamiltonRectangle.verticalPath (R : HamiltonRectangle) (s : ℝ) : HamiltonPath where
  field t := R.vertical (s,t)
  positive t := R.vertical_positive (s,t)
  entire t := R.vertical_entire (s,t)
  continuous m := ((R.vertical_smooth m).comp
    (by fun_prop : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ ((s,q.1),q.2)))).continuous

private theorem transport_vertical_smooth (R : HamiltonRectangle) (a b : ℝ) (F : entireSeries)
    (m : ℕ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ coeff m (transport (R.verticalPath a) b q.1 F).val q.2) := by
  have hB (j : ℕ) : ContDiff ℝ ∞
      (fun q : (ℝ × ℝ) × ℂ ↦ coeff j ((R.verticalPath a).field q.1.2) q.2) :=
    (R.vertical_smooth j).comp
      (by fun_prop : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℂ ↦ ((a,q.1.2),q.2)))
  have hF (j : ℕ) : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ coeff j F.val q.2) := by
    have hd : Differentiable ℂ (coeff j F.val) := fun z ↦ (F.property j z).differentiableAt
    have hc : ContDiff ℂ ∞ (coeff j F.val) := hd.contDiff
    exact (hc.restrict_scalars ℝ).comp contDiff_snd
  exact (contDiff_transport_family (fun _ : ℝ ↦ R.verticalPath a) b (fun _ : ℝ ↦ F) hB hF m).comp
    (by fun_prop : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (((0 : ℝ),q.1),q.2)))

private def rectangleFill (R : HamiltonRectangle) (a b : ℝ) (F : entireSeries) (p : RectangleParameter) :
    entireSeries :=
  transport (R.horizontalPath p.2) a p.1 (transport (R.verticalPath a) b p.2 F)

private theorem rectangleFill_smooth (R : HamiltonRectangle) (a b : ℝ) (F : entireSeries) :
    SmoothRectangleSeries (fun p ↦ (rectangleFill R a b F p).val) := by
  intro m
  have hB (j : ℕ) : ContDiff ℝ ∞
      (fun q : (ℝ × ℝ) × ℂ ↦ coeff j ((R.horizontalPath q.1.1).field q.1.2) q.2) :=
    (R.horizontal_smooth j).comp
      (by fun_prop : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℂ ↦ ((q.1.2,q.1.1),q.2)))
  have h := contDiff_transport_family R.horizontalPath a (fun t ↦ transport (R.verticalPath a) b t F)
    hB (transport_vertical_smooth R a b F) m
  exact h.comp
    (by fun_prop : ContDiff ℝ ∞ (fun q : RectangleParameter × ℂ ↦ ((q.1.2,q.1.1),q.2)))

private theorem entire_bracket' {F G : Series} (hF : Entire F) (hG : Entire G) :
    Entire (bracket F G) := by
  have h := (poissonBracket ⟨F,hF⟩ ⟨G,hG⟩).property
  rw [poissonBracket_apply] at h
  exact h

private theorem bracket_sub_right' {A F G : Series} (hA : Entire A) (hF : Entire F) (hG : Entire G) :
    bracket A (F - G) = bracket A F - bracket A G := by
  have h := (poissonBracket ⟨A,hA⟩).map_sub
    (⟨F,hF⟩ : entireSeries) (⟨G,hG⟩ : entireSeries)
  simpa only [Subalgebra.coe_sub, poissonBracket_apply] using congrArg Subtype.val h

private theorem flat_residual_algebra (H V P Q G : entireSeries)
    (hflat : P - Q + poissonBracket H V = 0) :
    poissonBracket P G + poissonBracket H (poissonBracket V G) -
        (poissonBracket Q G + poissonBracket V (poissonBracket H G)) = 0 := by
  have hJ := hamiltonian_jacobi H V G
  rw [← poissonBracket_eq_hamiltonian] at hJ
  have he : poissonBracket H (poissonBracket V G) =
      poissonBracket (poissonBracket H V) G + poissonBracket V (poissonBracket H G) := by
    simpa only [poissonBracket_eq_hamiltonian] using hJ
  rw [he]
  have h := LinearMap.congr_fun (congrArg (⇑poissonBracket) hflat) G
  simp only [map_add, map_sub, map_zero, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.zero_apply] at h
  rw [← h]
  abel

/-- The two oriented paths around a rectangle of a smooth flat Hamiltonian family
induce the same algebra equivalence on entire coefficient series. -/
theorem rectangle (R : HamiltonRectangle) (a b s t : ℝ) (F : entireSeries) :
    transport (R.verticalPath s) b t (transport (R.horizontalPath b) a s F) =
      transport (R.horizontalPath t) a s (transport (R.verticalPath a) b t F) := by
  let G := fun p ↦ (rectangleFill R a b F p).val
  let H := R.horizontal
  let V := R.vertical
  let X : RectangleParameter := (1,0)
  let Y : RectangleParameter := (0,1)
  have hG := rectangleFill_smooth R a b F
  have hGe (p : RectangleParameter) : Entire (G p) := (rectangleFill R a b F p).property
  have hleft (p : RectangleParameter) : rectangleDirection X G p = bracket (H p) (G p) := by
    ext m z
    obtain ⟨σ,β⟩ := p
    have h1 := hasDerivAt_rectangleLeft hG σ β m z
    have h2 := (transport_solves (R.horizontalPath β) a (transport (R.verticalPath a) b β F)).equation m σ z
    exact h1.unique h2
  let residual := fun p ↦ rectangleDirection Y G p - bracket (V p) (G p)
  have hResidual : SmoothRectangleSeries residual :=
    (hG.direction Y).sub (R.vertical_smooth.bracket hG R.vertical_entire hGe)
  have hAtLeft (β : ℝ) : residual (a,β) = 0 := by
    have hbase (r : ℝ) : G (a,r) = (transport (R.verticalPath a) b r F).val := by
      simp [G, rectangleFill, transport_refl]
    unfold residual
    rw [sub_eq_zero, hbase β]
    ext m z
    have h1 := hasDerivAt_rectangleRight hG a β m z
    have h2 := (transport_solves (R.verticalPath a) b F).equation m β z
    change HasDerivAt (fun r : ℝ ↦ coeff m (G (a,r)) z) _ β at h1
    simp_rw [hbase] at h1
    exact h1.unique h2
  have hResidualEquation (p : RectangleParameter) :
      rectangleDirection X residual p = bracket (H p) (residual p) := by
    change rectangleDirection X (fun q ↦ rectangleDirection Y G q - bracket (V q) (G q)) p = _
    rw [rectangleDirection_sub (hG.direction Y)
        (R.vertical_smooth.bracket hG R.vertical_entire hGe),
      rectangleDirection_comm G hG X Y p, funext hleft,
      rectangleDirection_bracket R.horizontal_smooth hG R.horizontal_entire hGe,
      rectangleDirection_bracket R.vertical_smooth hG R.vertical_entire hGe,
      hleft, show residual p = _ from rfl, bracket_sub_right' (R.horizontal_entire p)
        (entire_rectangleDirection hG hGe Y p) (entire_bracket' (R.vertical_entire p) (hGe p))]
    let h : entireSeries := ⟨H p, R.horizontal_entire p⟩
    let v : entireSeries := ⟨V p, R.vertical_entire p⟩
    let dg : entireSeries := ⟨rectangleDirection Y G p, entire_rectangleDirection hG hGe Y p⟩
    let g : entireSeries := ⟨G p, hGe p⟩
    let dh : entireSeries := ⟨rectangleDirection Y H p,
      entire_rectangleDirection R.horizontal_smooth R.horizontal_entire Y p⟩
    let dv : entireSeries := ⟨rectangleDirection X V p,
      entire_rectangleDirection R.vertical_smooth R.vertical_entire X p⟩
    have hflat : dh - dv + poissonBracket h v = 0 := by
      apply Subtype.ext
      rw [Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_zero, poissonBracket_apply]
      exact R.curvature p
    have hf := congrArg Subtype.val (flat_residual_algebra h v dh dv g hflat)
    simp only [Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_zero, poissonBracket_apply] at hf
    dsimp only [h, v, g, dh, dv] at hf
    linear_combination hf
  have hResZero (p : RectangleParameter) : residual p = 0 := by
    let β := p.2
    have hr : SolvesTransport (R.horizontalPath β) a 0 (fun σ ↦ residual (σ,β)) := by
      refine ⟨hAtLeft β, fun m σ z ↦ ?_⟩
      have h := hasDerivAt_rectangleLeft hResidual σ β m z
      rw [hResidualEquation] at h
      exact h
    have hz : SolvesTransport (R.horizontalPath β) a 0 (fun _ ↦ 0) := by
      refine ⟨rfl, fun m σ z ↦ ?_⟩
      have h : bracket ((R.horizontalPath β).field σ) 0 = 0 := by
        let b : entireSeries := ⟨(R.horizontalPath β).field σ, (R.horizontalPath β).entire σ⟩
        simpa only [hamiltonianDerivation_apply, Subalgebra.coe_zero] using
          congrArg Subtype.val ((hamiltonianDerivation b).map_zero)
      rw [h, map_zero, Pi.zero_apply]
      exact hasDerivAt_const _ _
    exact congrFun (transport_unique hr hz) p.1
  have hv : SolvesTransport (R.verticalPath s) b (transport (R.horizontalPath b) a s F).val
      (fun β ↦ G (s,β)) := by
    refine ⟨?_, fun m β z ↦ ?_⟩
    · simp [G, rectangleFill, transport_refl]
    · have h := hasDerivAt_rectangleRight hG s β m z
      have he := sub_eq_zero.mp (hResZero (s,β))
      change rectangleDirection Y G (s,β) = bracket (V (s,β)) (G (s,β)) at he
      rw [he] at h
      exact h
  exact Subtype.ext (congrFun (transport_unique (transport_solves _ _ _) hv) t)

end FormalNeighborhoods
