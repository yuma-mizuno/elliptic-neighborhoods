module

public import FormalNeighborhoods.Analytic.Regular

/-! The two coordinate pullbacks detect the entire map on each thickened axis. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Analytic
open PowerSeries Filter TauCeti
open scoped Topology Manifold ContDiff
variable {m n : ℕ} {F Z V : Series}
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.holomorphicStructureSheaf TauCeti.closedAnalyticSubspace

open TopCat.Presheaf.quotientIdealSheaf

private theorem top_eq {X Y : LocallyRingedSpace.{0}} {f g : X ⟶ Y}
    (h : LocallyRingedSpace.uliftMap.{0} f = LocallyRingedSpace.uliftMap.{0} g)
    (s : Y.presheaf.obj (op ⊤)) : f.c.app (op ⊤) s = g.c.app (op ⊤) s := by
  let ev (u : X.ulift.{0} ⟶ Y.ulift.{0}) : X.presheaf.obj (op ⊤) :=
    (u.c.app (op ⊤) (ULift.up s)).down
  have he (v : X ⟶ Y) : ev (LocallyRingedSpace.uliftMap v) = v.c.app (op ⊤) s := by
    unfold ev
    rw [LocallyRingedSpace.uliftMap_c_app]
    rfl
  rw [← he f, ← he g, h]

theorem jetAt_of_stalkIdeal {a : ℂ} (s : AxisHol.stalk (a,0))
    {f : Plane → ℂ} (hs : toFilterGerm 𝓘(ℂ, Plane) Plane (a,0) (𝓝 (a,0)) le_rfl s = f)
    (h : s ∈ AxisHol.stalkIdeal (axisIdeal m) (a,0)) :
    JetEq (m+1) (jetAt f a) 0 := by
  rw [axisIdeal, TopCat.Presheaf.stalkIdeal_span, Set.image_singleton, Ideal.mem_span_singleton] at h
  obtain ⟨t,ht⟩ := h
  obtain ⟨g,hg,e⟩ := exists_analyticAt_toFilterGerm_eq _ t
  erw [ht, map_mul, e _ le_rfl, map_pow, map_pow,
    toFilterGerm_germ (x := (a,0)) (U := ⊤) le_rfl trivial _ (Prod.snd : Plane → ℂ)
      (fun y ↦ ofAnalyticOnNhd_apply _ _ y),
    ← Germ.coe_pow, ← Germ.coe_mul, Germ.coe_eq] at hs
  have he : (fun t ↦ f (a,t)) =ᶠ[𝓝 0] (fun t : ℂ ↦ t)^(m+1) * (fun t ↦ g (a,t)) :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually hs.symm
  have ha : AnalyticAt ℂ (fun t ↦ g (a,t)) 0 := hg.comp (analyticAt_const.prod analyticAt_id)
  have hi : AnalyticAt ℂ (fun t : ℂ ↦ t) 0 := analyticAt_id
  intro i hi'
  rw [jetAt,taylorSeries_congr he,taylorSeries_mul (hi.pow _) ha,taylorSeries_pow hi,
    taylorSeries_id, coeff_X_pow_mul',map_zero, ite_eq_right (by omega)]

/-- Restriction of ambient global holomorphic sections to the closed analytic thickening of order
`m`. -/
def traceAxis (m : ℕ) := restrictRingHom AxisHol (axisIdeal m) (zeroLocus (axisIdeal m)) ⊤

theorem read_top {f g : Plane → Plane}
    (hf : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω f)
    (hg : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω g)
    (he : (axisIdeal m).map (precompTop 𝓘(ℂ, Plane) Plane f hf) ≤ axisIdeal m)
    (he' : (axisIdeal m).map (precompTop 𝓘(ℂ, Plane) Plane g hg) ≤ axisIdeal m)
    (e : mapOver.{0} hf he = mapOver.{0} hg he')
    (c : Plane → ℂ) (hc : ∀ p, AnalyticAt ℂ c p) (a : ℂ) :
    JetEq (m+1) (jetAt (c ∘ f) a) (jetAt (c ∘ g) a) := by
  let t := ofAnalyticOnNhd (U := ⊤) c (fun p _ ↦ hc p)
  let s := precomp 𝓘(ℂ, Plane) Plane f hf (op ⊤) t
  let s' := precomp 𝓘(ℂ, Plane) Plane g hg (op ⊤) t
  have hl := congrArg Over.Hom.left e
  rw [mapOver_left,mapOver_left] at hl
  have h : traceAxis m s = traceAxis m s' :=
    (map_c_app_restrictRingHom hf he ⊤ t).symm.trans
      ((top_eq hl (traceAxis m t)).trans (map_c_app_restrictRingHom hg he' ⊤ t))
  let z : zeroLocus (axisIdeal m) := ⟨(a,0),(on_axis m _).mpr rfl⟩
  let γ := ConcreteCategory.hom (AxisHol.germ ⊤ (a,0) trivial)
  have hq : Ideal.Quotient.mk (AxisHol.stalkIdeal (axisIdeal m) (a,0)) (γ s) =
      Ideal.Quotient.mk _ (γ s') := by
    let atZ (w : (closedAnalyticSubspace (axisIdeal m)).presheaf.obj (op ⊤)) :=
      (sectionsEquiv AxisHol (axisIdeal m) (zeroLocus (axisIdeal m)) ⊤ w).val ⟨z,trivial⟩
    have aux (w : AxisHol.obj (op ⊤)) : atZ (traceAxis m w) = Ideal.Quotient.mk
        (AxisHol.stalkIdeal (axisIdeal m) (a,0)) (γ w) :=
      sectionsEquiv_restrictRingHom_apply (Z := zeroLocus (axisIdeal m)) ⊤ w ⟨z,trivial⟩
    rw [← aux s, ← aux s', h]
  have hs : toFilterGerm 𝓘(ℂ, Plane) Plane (a,0) (𝓝 (a,0)) le_rfl (γ s) = c ∘ f :=
    toFilterGerm_germ le_rfl trivial _ _ (fun x ↦ (precomp_apply 𝓘(ℂ, Plane) Plane f hf (op ⊤) t x).trans
      (ofAnalyticOnNhd_apply _ _ _))
  have hs' : toFilterGerm 𝓘(ℂ, Plane) Plane (a,0) (𝓝 (a,0)) le_rfl (γ s') = c ∘ g :=
    toFilterGerm_germ le_rfl trivial _ _ (fun x ↦ (precomp_apply 𝓘(ℂ, Plane) Plane g hg (op ⊤) t x).trans
      (ofAnalyticOnNhd_apply _ _ _))
  have ejet := jetAt_of_stalkIdeal (γ s - γ s') (f := c ∘ f - c ∘ g)
    (by rw [map_sub,hs,hs',Germ.coe_sub]) (Ideal.Quotient.eq.mp hq)
  have aux (u : Plane → Plane) (hu : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω u) :
      AnalyticAt ℂ (fun t ↦ c (u (a,t))) 0 :=
    ((hc _).comp (contMDiffAt_iff_contDiffAt.mp (hu (a,0))).analyticAt).comp
      (analyticAt_const.prod analyticAt_id)
  intro j hj
  have ej := ejet j hj
  change coeff j (taylorSeries ((fun t ↦ c (f (a,t))) - (fun t ↦ c (g (a,t)))) 0) = _ at ej
  rw [taylorSeries_sub (aux f hf) (aux g hg),map_sub,map_zero,sub_eq_zero] at ej
  exact ej

end FormalNeighborhoods.Analytic

namespace FormalNeighborhoods
open PowerSeries CategoryTheory TauCeti
open scoped Manifold ContDiff
variable {d : Data} {Y Y' : ℕ ⥤ ComplexAnalyticSpace.{0}}

open Analytic

/-- A formal-plane morphism determines both coordinate series uniquely. -/
theorem HasCoordinates.injective {f : formalPlane ⟶ formalPlane} {Z V W T : Series}
    (hf : HasCoordinates f Z V) (hg : HasCoordinates f W T) : Z = W ∧ V = T := by
  constructor
  · ext i z
    obtain ⟨u,he,ef⟩ := hf i
    obtain ⟨v,he',eg⟩ := hg i
    have q := read_top u v he he' (ef.symm.trans eg) Prod.fst (fun _ ↦ analyticAt_fst) z
    have h := ((polynomialAt_represents i Z z).symm.trans (q.trans (polynomialAt_represents i W z))) i (by omega)
    simpa only [coeff_evaluateSeries] using h
  · ext i z
    obtain ⟨u,he,ef⟩ := hf i
    obtain ⟨v,he',eg⟩ := hg i
    have q := read_top u v he he' (ef.symm.trans eg) Prod.snd (fun _ ↦ analyticAt_snd) z
    have h := ((polynomialAt_represents i V z).symm.trans (q.trans (polynomialAt_represents i T z))) i (by omega)
    simpa only [coeff_evaluateSeries] using h

end FormalNeighborhoods
