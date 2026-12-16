module

public import FormalNeighborhoods.Analytic.Boundary.Jets
import TauCeti.Analysis.Calculus.PeriodicDeriv
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Deck transformations of weighted equation lifts

Periodic lifts of theta generators determine a formal shift by the second period, with the
original theta multiplier as its normal coefficient. The resulting deck chart satisfies weighted
covariance for all the lifts and can be chosen analytically in families.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods
open PowerSeries WallConstantTerm

private def translateFunctions (t : ℂ) : (ℂ → ℂ) →+* (ℂ → ℂ) where
  toFun f z := f (z+t)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def translateSeries (t : ℂ) : Series →+* Series := PowerSeries.map (translateFunctions t)

private theorem coeff_translate (t : ℂ) (F : Series) (j : ℕ) (z : ℂ) :
    coeff j (translateSeries t F) z = coeff j F (z+t) :=
  congrFun (PowerSeries.coeff_map (translateFunctions t) j F) z

private theorem translateSeries_eq_of_periodic {F : Series} (h : PeriodicSeries F) :
    translateSeries 1 F = F := by
  ext j z
  exact (coeff_translate 1 F j z).trans (h j z)

private theorem translateSeries_pull (t : ℂ) (Z V L : Series) :
    translateSeries t (Series.pull Z V L) = Series.pull (translateSeries t Z) (translateSeries t V) L := by
  ext j z
  rw [coeff_translate]
  simp only [Series.pull,coeff_mk,coeff_translate]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  rw [← coeff_translate t]
  have hC : translateSeries t (C (coeff 0 Z)) = C (coeff 0 (translateSeries t Z)) := by
    rw [translateSeries,PowerSeries.map_C,PowerSeries.coeff_map]
  rw [map_mul,map_pow,map_pow,map_sub,hC]

private theorem Series.pull_shift_base_periodic {Z V L : Series} (pL : PeriodicSeries L) :
    Series.pull (Z + C 1) V L = Series.pull Z V L := by
  have h₀ : coeff 0 (Z + C 1) = coeff 0 Z + 1 := by rw [map_add,coeff_zero_C]
  have he : Z + C 1 - C (coeff 0 Z + 1) = Z - C (coeff 0 Z) := by
    rw [map_add]
    abel
  ext j z
  simp only [Series.pull,coeff_mk,h₀,he,Pi.add_apply,Pi.one_apply]
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro m hm
  rw [(pL l).iteratedDeriv m (coeff 0 Z z)]

variable {d : Data} {r k : ℕ}

/-- Periodicity of the weighted generator identities forces periodicity of the base coordinates and
normal frame. -/
theorem periodic_formal_coordinates (D : ThetaCone d r k)
    {L : Fin r → Series} (hL : ∀ i, coeff 0 (L i) = D.x i) (pL : ∀ i, PeriodicSeries (L i))
    {Z V u : Series} {τ : ℂ} (hZ : coeff 0 Z = fun z ↦ z+τ) (hV : coeff 0 V = 0)
    (hu : coeff 0 u = 1) (hs : PeriodicSeries (u * V))
    (hy : ∀ i, PeriodicSeries (u ^ D.w i * Series.pull Z V (L i))) :
    PeriodicSeries (Z - Series.base) ∧ PeriodicSeries V ∧ PeriodicSeries u := by
  let Z' := translateSeries 1 Z - C 1
  let V' := translateSeries 1 V
  let u' := translateSeries 1 u
  have hZ' : coeff 0 Z' = coeff 0 Z := by
    funext z
    simp only [Z',map_sub,Pi.sub_apply,coeff_translate,coeff_zero_C,hZ,Pi.one_apply]
    ring
  have hV' : coeff 0 V' = 0 := by
    funext z
    rw [coeff_translate,hV]
    rfl
  have hu' : coeff 0 u' = 1 := by
    funext z
    rw [coeff_translate,hu]
    rfl
  have hs' : u * V = u' * V' := by
    change _ = translateSeries 1 u * translateSeries 1 V
    rw [← map_mul, translateSeries_eq_of_periodic hs]
  have hy' (i : Fin r) :
      u ^ D.w i * Series.pull Z V (L i) = u' ^ D.w i * Series.pull Z' V' (L i) := by
    rw [← translateSeries_eq_of_periodic (hy i),map_mul,map_pow,translateSeries_pull]
    have he : translateSeries 1 Z = Z' + C 1 := by simp [Z']
    rw [he,Series.pull_shift_base_periodic (pL i)]
  obtain ⟨hZeq,hVeq,hUeq⟩ :=
    D.formal_boundary_coordinates_unique hL hZ'.symm hV hV' hu hu' hs' hy'
  refine ⟨?_,?_,?_⟩
  · intro j z
    have hz : coeff j Z z = coeff j (translateSeries 1 Z - C (1 : ℂ → ℂ)) z :=
      congrArg (fun F : Series ↦ coeff j F z) hZeq
    simp only [map_sub,Pi.sub_apply,coeff_translate,Series.base,coeff_C] at hz ⊢
    split_ifs with hj
    · subst j
      simp [hZ]
    · simp [hj] at hz
      simpa only [Pi.zero_apply,sub_zero] using hz.symm
  · intro j z
    exact (coeff_translate _ _ _ _).symm.trans (congrArg (fun F : Series ↦ coeff j F z) hVeq).symm
  · intro j z
    exact (coeff_translate _ _ _ _).symm.trans (congrArg (fun F : Series ↦ coeff j F z) hUeq).symm

private theorem entire_C {f : ℂ → ℂ} (h : ∀ z, AnalyticAt ℂ f z) : Entire (C f) := by
  intro j z
  rw [coeff_C]
  split_ifs
  · exact h z
  · exact analyticAt_const

private theorem periodic_C {f : ℂ → ℂ} (h : Function.Periodic f 1) : PeriodicSeries (C f) := by
  intro j z
  rw [coeff_C]
  split_ifs
  · exact h z
  · rfl

/-- Polynomial equations homogeneous in their normal and weighted affine coordinates
define a periodic formal transition for their lifted generators. -/
theorem ThetaCone.exists_equationDeck (D : ThetaCone d r k)
    {L : Fin r → Series} (eL : ∀ i, Entire (L i)) (pL : ∀ i, PeriodicSeries (L i))
    (hL : ∀ i, coeff 0 (L i) = D.x i)
    {G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ}
    (hg : ∀ j, (G j).IsWeightedHomogeneous (coneWeights D.w) (D.e j))
    (hg₀ : ∀ j, ThetaCone.specializeNormal r (G j) = D.R j)
    (hLG : ∀ j, poleNumeratorEval L (G j) = 0) :
    ∃ T : ChartMap,
      (Entire T.Z ∧ Entire T.R ∧ PeriodicSeries (T.Z - Series.base) ∧ PeriodicSeries T.R) ∧
      (coeff 0 T.Z = (fun z ↦ z + d.τ) ∧ coeff 0 T.R = d.factor (0,1)) ∧
      ∀ i, T.act (L i) = T.R ^ D.w i * L i := by
  let Q := standardChart (0 : Walls d) 0
  let f := d.factor (0,1)
  let F : Series := C f
  have hQ : coeff 0 Q.R = f := (standardChart_leading (0 : Walls d) 0).2
  have eF : Entire F := entire_C fun z ↦ hQ ▸ (standardChart_regular (0 : Walls d) 0).2.1 0 z
  have pF : PeriodicSeries F := periodic_C (hQ ▸ (standardChart_regular (0 : Walls d) 0).2.2.2 0)
  let s := F * X
  let y (i : Fin r) := F ^ D.w i * L i
  have hS : coeff 0 s = 0 := by simp [s,mul_comm F X]
  have hY (i : Fin r) : coeff 0 (y i) = D.x i ∘ (fun z ↦ z+d.τ) := by
    change coeff 0 (F ^ D.w i * L i) = _
    rw [coeff_zero_eq_constantCoeff_apply,map_mul,map_pow,constantCoeff_C,← coeff_zero_eq_constantCoeff_apply,hL]
    funext z
    simpa [f,Data.shift] using ((thetaPiece_mem_iff.mp (D.generator_mem i)).2 (0,1) z).symm
  have hEq (j : Fin k) : MvPolynomial.aeval (Sum.elim (fun _ ↦ s) y) (G j) = 0 := by
    let g : Unit ⊕ Fin r → Series := Sum.elim (fun _ ↦ X) L
    have he : Sum.elim (fun _ ↦ s) y = fun l ↦ F ^ coneWeights D.w l * g l := by
      funext l
      cases l with
      | inl l => change F * X = F ^ (1 : ℕ) * X; rw [pow_one]
      | inr i => rfl
    rw [he,aeval_weighted_scale (hg j)]
    exact mul_eq_zero_of_right _ (hLG j)
  obtain ⟨Z,V,u,⟨hZ,hV,hu,hs,hy⟩,hHol⟩ :=
    D.exists_formal_boundary_coordinates eL hL hg hg₀ hLG (fun z ↦ z+d.τ) s y hS hY hEq
  have hHol' (p : ℂ) : Z ∈ Series.coeffsAnalytic p ∧ V ∈ Series.coeffsAnalytic p ∧
      u ∈ Series.coeffsAnalytic p :=
    hHol p (analyticAt_id.add analyticAt_const) (fun j ↦ eF.mul Entire.X j p)
      (fun i j ↦ (Series.coeffsAnalytic p).mul_mem
        ((Series.coeffsAnalytic p).pow_mem (fun l ↦ eF l p) _) (fun l ↦ eL i l p) j)
  have hPer : PeriodicSeries (Z - Series.base) ∧ PeriodicSeries V ∧ PeriodicSeries u :=
    periodic_formal_coordinates D hL pL hZ hV hu (hs ▸ pF.mul PeriodicSeries.X)
      (fun i ↦ hy i ▸ (pF.power _).mul (pL i))
  let R : Series := PowerSeries.mk fun j ↦ coeff (j+1) V
  have hVR : V = X * R := by
    apply PowerSeries.ext
    intro j
    cases j with
    | zero => rw [hV,coeff_zero_X_mul]
    | succ j => rw [coeff_succ_X_mul,coeff_mk]
  have hUR : u * R = F := by
    apply X_mul_injective
    change X * (u * R) = X * F
    calc
      X * (u * R) = u * (X * R) := by ring
      _ = s := by rw [← hVR,← hs]
      _ = X * F := mul_comm _ _
  have hR : coeff 0 R = f := by
    have he := congrArg (coeff 0) hUR
    rw [coeff_zero_eq_constantCoeff_apply,map_mul,← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, hu, one_mul,coeff_zero_C] at he
    exact he
  have hun : IsUnit u := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [← coeff_zero_eq_constantCoeff_apply,hu]
    exact isUnit_one
  let T : ChartMap := ⟨Z,R⟩
  refine ⟨T, ⟨fun j z ↦ (hHol' z).1 j,?_,hPer.1,?_⟩, ⟨hZ,hR⟩,?_⟩
  · intro j z
    change AnalyticAt ℂ (coeff j R) z
    rw [show coeff j R = coeff (j+1) V from coeff_mk _ _]
    exact (hHol' z).2.1 (j+1)
  · intro j z
    change coeff j R (z+1) = coeff j R z
    rw [show coeff j R = coeff (j+1) V from coeff_mk _ _]
    exact hPer.2.1 (j+1) z
  · intro i
    have he := hy i
    change F ^ D.w i * L i = _ at he
    rw [← hUR,mul_pow,mul_assoc,hVR] at he
    exact ((hun.pow _).mul_left_cancel he).symm

/-- The uniquely determined boundary coordinates provide analytic deck transitions
for an analytic family of equation lifts. -/
theorem ThetaCone.exists_equationDeck_family {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P] (D : ThetaCone d r k)
    {L : P → Fin r → Series} (eL : ∀ p i, JointAnalyticAt (fun t ↦ L t i) p)
    (pL : ∀ t i, PeriodicSeries (L t i)) (hL : ∀ t i, coeff 0 (L t i) = D.x i)
    {G : P → Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ}
    (hg : ∀ t j, (G t j).IsWeightedHomogeneous (coneWeights D.w) (D.e j))
    (hg₀ : ∀ t j, ThetaCone.specializeNormal r (G t j) = D.R j)
    (hLG : ∀ t j, poleNumeratorEval (L t) (G t j) = 0) :
    ∃ T : P → ChartMap,
      (∀ p, JointAnalyticAt (fun t ↦ (T t).Z) p ∧ JointAnalyticAt (fun t ↦ (T t).R) p) ∧
      ∀ t, (Entire (T t).Z ∧ Entire (T t).R ∧
        PeriodicSeries ((T t).Z - Series.base) ∧ PeriodicSeries (T t).R) ∧
        (coeff 0 (T t).Z = (fun z ↦ z + d.τ) ∧ coeff 0 (T t).R = d.factor (0,1)) ∧
        ∀ i, (T t).act (L t i) = (T t).R ^ D.w i * L t i := by
  choose T hReg hLead hCov using fun t ↦ D.exists_equationDeck
    (fun i ↦ (eL t i).entire) (pL t) (hL t) (hg t) (hg₀ t) (hLG t)
  let F : Series := C (d.factor (0,1))
  let V (t : P) := X * (T t).R
  have hUnit (t : P) : IsUnit (T t).R := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, (hLead t).2,
      Pi.isUnit_iff]
    exact fun z ↦ isUnit_iff_ne_zero.mpr (d.factor_nonzero (0,1) z)
  let u (t : P) : Series := F * (↑(hUnit t).unit⁻¹ : Series)
  have hUR (t : P) : u t * (T t).R = F := by
    let b := (hUnit t).unit
    change (F * ↑b⁻¹) * (T t).R = F
    have hb : (↑b : Series) = (T t).R := (hUnit t).unit_spec
    rw [mul_assoc, ← hb, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have hu (t : P) : coeff 0 (u t) = 1 := by
    have he := congrArg (coeff 0) (hUR t)
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply (u t),
      ← coeff_zero_eq_constantCoeff_apply (T t).R, (hLead t).2] at he
    rw [show coeff 0 F = d.factor (0,1) from coeff_zero_C _] at he
    exact funext fun z ↦ mul_right_cancel₀ (d.factor_nonzero (0,1) z)
      ((congrFun he z).trans (one_mul _).symm)
  have eF : Entire F := entire_C fun z ↦ by
    have h := (standardChart_regular (0 : Walls d) 0).2.1 0 z
    rw [(standardChart_leading (0 : Walls d) 0).2] at h
    exact h
  refine ⟨T, fun p ↦ ?_, fun t ↦ ⟨hReg t,hLead t,hCov t⟩⟩
  have hs (t : P) : F * X = u t * V t := by
    rw [← hUR t]
    dsimp only [V]
    rw [mul_comm X, ← mul_assoc, hUR]
  have hy (t : P) (i : Fin r) :
      F ^ D.w i * L t i = u t ^ D.w i * Series.pull (T t).Z (V t) (L t i) := by
    rw [← hUR t,mul_pow,mul_assoc]
    rw [show Series.pull (T t).Z (V t) (L t i) = (T t).act (L t i) from rfl, hCov t i]
  have eF' : JointAnalyticAt (fun _ : P ↦ F) p := .const eF
  have hReg' := D.formal_boundary_coordinates_analytic (fun i ↦ eL p i) hL
    (fun z ↦ analyticAt_snd.add (analyticAt_const (v := d.τ)))
    (eF'.mul (.X p)) (fun i ↦ (eF'.pow _).mul (eL p i))
    (fun t ↦ (hLead t).1) (fun t ↦ coeff_zero_X_mul _) hu hs hy
  refine ⟨hReg'.1, fun j z ↦ ?_⟩
  simpa only [V,coeff_succ_X_mul] using hReg'.2.1 (j+1) z

end FormalNeighborhoods
