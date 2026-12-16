module

public import FormalNeighborhoods.Cylinder.Deck.Action
public import FormalNeighborhoods.Cylinder.Rigidity
import TauCeti.Analysis.Analytic.Constructions

/-! # Extracting holomorphic coordinate series from an analytic axis map -/
@[expose] public section
noncomputable section

namespace FormalNeighborhoods.CylinderCover

open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry TauCeti
open LocallyRingedSpace closedAnalyticSubspace holomorphicStructureSheaf PowerSeries Analytic
open scoped Manifold ContDiff

private theorem analytic_jet_coeff (n : ℕ) {f : Plane → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f (z,0)) : AnalyticAt ℂ (fun w ↦ coeff n (jetAt f w)) z := by
  induction n generalizing f z with
  | zero =>
    simp only [jetAt_zero]
    exact hf.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  | succ n ih =>
    let f₀ := fun w : Plane ↦ f (w.1,0)
    have h₀ : AnalyticAt ℂ f₀ (z,0) := hf.comp_of_eq (analyticAt_fst.prod analyticAt_const) rfl
    obtain ⟨g,hg,he⟩ := (hf.sub h₀).exists_eventuallyEq_sub_smul
      (Eventually.of_forall fun x ↦ sub_self (f (x,0)))
    have hh : ∀ᶠ w in 𝓝 z, coeff (n+1) (jetAt f w) = coeff n (jetAt g w) := by
      have hnear := (continuous_id.prodMk continuous_const).continuousAt.eventually he.eventually_nhds
      filter_upwards [hnear, hf.eventually_analyticAt_curry_right, hg.eventually_analyticAt_curry_right] with w hw hf' hg'
      have hDiff : (fun v : ℂ ↦ f (w,v) - f (w,0)) =ᶠ[𝓝 0] fun v ↦ v * g (w,v) := by
        have hcw : ContinuousAt (fun _ : ℂ ↦ w) 0 := continuousAt_const
        filter_upwards [(hcw.prodMk_nhds continuousAt_id).eventually hw] with v hv
        simpa [f₀, smul_eq_mul] using hv
      have hj := congrArg (coeff (R := ℂ) (n+1)) (taylorSeries_congr hDiff)
      change coeff (n+1) (taylorSeries ((fun v ↦ f (w,v)) - fun _ ↦ f (w,0)) 0) =
        coeff (n+1) (taylorSeries ((_root_.id : ℂ → ℂ) * fun v ↦ g (w,v)) 0) at hj
      rw [taylorSeries_sub hf' analyticAt_const, taylorSeries_mul analyticAt_id hg',
        show taylorSeries (_root_.id : ℂ → ℂ) 0 = X from taylorSeries_id,
        coeff_succ_X_mul, map_sub, taylorSeries_const, coeff_C_of_ne_zero (Nat.succ_ne_zero n),
        sub_zero] at hj
      exact hj
    exact (ih hg).congr (EventuallyEq.symm hh)

private def jetOfGerm (z : ℂ) (r : O z) : ℂ⟦X⟧ :=
  jetAt (Classical.choose (exists_analyticAt_toFilterGerm_eq (z, (0 : ℂ)) r)) z

private theorem jetOfGerm_eq (z : ℂ) (r : O z) {f : Plane → ℂ} (h : toG z r = f) :
    jetOfGerm z r = jetAt f z := by
  have he := (Classical.choose_spec (exists_analyticAt_toFilterGerm_eq (z, (0 : ℂ)) r)).2 _ le_rfl
  have hcz : ContinuousAt (fun _ : ℂ ↦ z) 0 := continuousAt_const
  exact taylorSeries_congr ((hcz.prodMk_nhds continuousAt_id).eventually
    (Germ.coe_eq.mp (he.symm.trans h)))

private theorem jetOfGerm_eq_of_diff {z : ℂ} {r r' : O z} (m : ℕ)
    (h : transverse z ^ (m+1) ∣ r-r') :
    JetEq (m+1) (jetOfGerm z r) (jetOfGerm z r') := by
  obtain ⟨q,hq⟩ := h
  have hIdeal : r-r' ∈ AxisHol.stalkIdeal (axisIdeal m) (z,0) := by
    rw [axisIdeal, TopCat.Presheaf.stalkIdeal_span, Set.image_singleton, Ideal.mem_span_singleton]
    rw [map_pow]
    exact ⟨q,hq⟩
  obtain ⟨f,ef,hf⟩ := exists_analyticAt_toFilterGerm_eq (z,(0:ℂ)) r
  obtain ⟨g,eg,hg⟩ := exists_analyticAt_toFilterGerm_eq (z,(0:ℂ)) r'
  have hSub : toG z (r-r') = f-g := by rw [map_sub, hf, hg]
  have hs := jetAt_of_stalkIdeal (r-r') hSub hIdeal
  rw [jetOfGerm_eq z r (hf _ le_rfl), jetOfGerm_eq z r' (hg _ le_rfl)]
  intro j hj
  have hh := hs j hj
  change coeff j (taylorSeries ((fun t ↦ f (z,t)) - (fun t ↦ g (z,t))) 0) = _ at hh
  rw [taylorSeries_sub ef.curry_right eg.curry_right, map_sub, map_zero, sub_eq_zero] at hh
  exact hh

private def sourceZero (z : ℂ) : stage formalPlane 0 := (Quotient.axis 0).symm z

private abbrev sourcePt (m : ℕ) (z : ℂ) : stage formalPlane m := point formalPlane (sourceZero z) m

private theorem sourcePt_axis (m : ℕ) (z : ℂ) : Quotient.axis m (sourcePt m z) = z :=
  (Quotient.axis_natural (homOfLE (Nat.zero_le m)) (sourceZero z)).trans ((Quotient.axis 0).apply_symm_apply z)

private def sourceProj (m : ℕ) (z : ℂ) : O z →+* R (stage formalPlane m) (sourcePt m z) :=
  pull (embed m) ((embed_base m _).trans (congrArg (fun w : ℂ ↦ (w, (0:ℂ))) (sourcePt_axis m z)))

private theorem sourceProj_surj (m : ℕ) (z : ℂ) : Function.Surjective (sourceProj m z) :=
  (embed_fiber m _).1

private theorem sourceProj_ker (m : ℕ) (z : ℂ) (r : O z) :
    sourceProj m z r = 0 ↔ transverse z ^ (m+1) ∣ r :=
  (embed_fiber m _).2 r

private theorem sourceProj_comp (z : ℂ) {i j : ℕ} (h : i ≤ j) (r : O z) :
    cutTo formalPlane (sourceZero z) h (sourceProj j z r) = sourceProj i z r := by
  refine DFunLike.congr_fun (f := (cutTo formalPlane (sourceZero z) h).comp _) ?_ r
  unfold cutTo sourceProj
  rw [pull_comp]
  congr 1
  exact embed_natural h

private theorem sourceProj_jet_eq {z : ℂ} {r r' : O z} {m : ℕ}
    (h : sourceProj m z r = sourceProj m z r') :
    JetEq (m+1) (jetOfGerm z r) (jetOfGerm z r') := by
  apply jetOfGerm_eq_of_diff m
  rw [← sourceProj_ker m z, map_sub, h, sub_self]


private abbrev AxisValues := ∀ (m : ℕ) (z : ℂ), R (stage formalPlane m) (sourcePt m z)

private theorem local_representative (S : AxisValues)
    (hS : ∀ m z, RegularAt (stage formalPlane m) (p := sourcePt m) (S m) z) (m : ℕ) (z : ℂ) :
    ∃ f : Plane → ℂ, AnalyticAt ℂ f (z,0) ∧
      ∀ᶠ w in 𝓝 z, ∃ r : O w, sourceProj m w r = S m w ∧ toG w r = f := by
  let q : ℂ → Plane := fun w ↦ (w,0)
  have hc : Continuous (sourcePt m) :=
    (arrow formalPlane (Nat.zero_le m)).base.hom.continuous.comp (Quotient.axis 0).symm.continuous
  have hq : Continuous q := continuous_id.prodMk continuous_const
  have hbase (w : ℂ) : (embed m).base (sourcePt m w) = q w :=
    (embed_base m _).trans (congrArg (fun u : ℂ ↦ (u,(0:ℂ))) (sourcePt_axis m w))
  obtain ⟨r,hr,he⟩ := regular_lift (hS m z) hc.continuousAt hq.continuousAt (sourceProj m)
    (fun s hs ↦ hs.pullback (embed m) hbase) (sourceProj_surj m z (S m z))
  obtain ⟨U,u,hu⟩ := hr
  let f := extend u
  have hor (w : ℂ) (hw : q w ∈ U) (E : ambient.presheaf.germ U (q w) hw u = r w) :
      toG w (r w) = f := by
    rw [← E]
    exact toFilterGerm_germ le_rfl hw u f (fun y ↦ (extend_apply u y).symm)
  obtain ⟨hz,_⟩ := hu.self_of_nhds
  refine ⟨f, contMDiffAt_modelSpace_omega_iff_analyticAt.mp (contMDiffAt_extend u ⟨q z,hz⟩), ?_⟩
  filter_upwards [he,hu] with w ew uw
  obtain ⟨hw,hw'⟩ := uw
  exact ⟨r w, ew, hor w hw hw'⟩

private theorem polynomial_md {F : Series} (eF : Entire F) (m : ℕ) :
    ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ) ω (polynomialAt m F) :=
  contMDiff_iff_contDiff.mpr (contDiff_iff_contDiffAt.mpr fun p ↦ (analytic_polynomialAt m eF p).contDiffAt)

private def polynomialGerm {F : Series} (eF : Entire F) (m : ℕ) (z : ℂ) : O z :=
  germOfContMDiff (polynomialAt m F) (polynomial_md eF m) (z,0)

private theorem exists_series_of_axis_values (S : AxisValues)
    (hS : ∀ m z, RegularAt (stage formalPlane m) (p := sourcePt m) (S m) z)
    (hcut : ∀ {i j : ℕ} (h : i ≤ j) z, cutTo formalPlane (sourceZero z) h (S j z) = S i z) :
    ∃ (F : Series) (eF : Entire F), ∀ m z, sourceProj m z (polynomialGerm eF m z) = S m z := by
  choose r hr using fun m z ↦ sourceProj_surj m z (S m z)
  let F : Series := PowerSeries.mk fun n z ↦ coeff n (jetOfGerm z (r n z))
  have hjet (m : ℕ) (z : ℂ) {a : O z} (ha : sourceProj m z a = S m z) :
      JetEq (m+1) (jetOfGerm z a) (evaluateSeries z F) := by
    intro j hj
    rw [coeff_evaluateSeries]
    change coeff j (jetOfGerm z a) = coeff j F z
    rw [show coeff j F = fun w ↦ coeff j (jetOfGerm w (r j w)) from coeff_mk _ _]
    have h : sourceProj j z a = sourceProj j z (r j z) := by
      rw [← sourceProj_comp z (show j ≤ m by omega),ha,hcut,hr]
    exact sourceProj_jet_eq h j (Nat.lt_succ_self j)
  have eF : Entire F := by
    intro m z
    obtain ⟨f,hf,he⟩ := local_representative S hS m z
    refine (analytic_jet_coeff m hf).congr ?_
    filter_upwards [he] with w hw
    obtain ⟨a,ha,ha'⟩ := hw
    have hh := hjet m w ha m (Nat.lt_succ_self m)
    rw [jetOfGerm_eq w a ha', coeff_evaluateSeries] at hh
    exact hh
  refine ⟨F,eF,fun m z ↦ ?_⟩
  obtain ⟨f,hf,he⟩ := local_representative S hS m z
  obtain ⟨a,ha,ha'⟩ := he.self_of_nhds
  let g := polynomialAt m F
  let b := polynomialGerm eF m z
  have hb : toG z b = g := toFilterGerm_germOfContMDiff _ _ le_rfl
  have hDiff : ∀ᶠ w in 𝓝 z, JetEq (m+1) (jetAt (f-g) w) 0 := by
    filter_upwards [he,hf.eventually_analyticAt_curry_right] with w hw hwf
    obtain ⟨u,hu,hu'⟩ := hw
    have hh := (hjet m w hu).trans (polynomialAt_represents m F w).symm
    rw [jetOfGerm_eq w u hu'] at hh
    intro j hj
    change coeff j (taylorSeries ((fun t ↦ f (w,t)) - (fun t ↦ g (w,t))) 0) = coeff j 0
    rw [taylorSeries_sub hwf (analytic_polynomialAt m eF (w,0)).curry_right, map_sub, map_zero, sub_eq_zero]
    exact hh j hj
  have hIde := stalkIdeal_axis m (z,0) (a-b)
    (f := f-g) (by rw [map_sub,ha',hb,← Germ.coe_sub])
    (local_division (hf.sub (analytic_polynomialAt m eF _)) hDiff)
  rw [axisIdeal, TopCat.Presheaf.stalkIdeal_span, Set.image_singleton, Ideal.mem_span_singleton, map_pow] at hIde
  have hEq : sourceProj m z (a-b) = 0 := (sourceProj_ker m z (a-b)).2 hIde
  rw [map_sub,ha,sub_eq_zero] at hEq
  exact hEq.symm


private def readSection (f : formalPlane ⟶ formalPlane) (c : AxisHol.obj (op ⊤)) : AxisValues :=
  fun m z ↦ (stage formalPlane m).presheaf.germ ⊤ (sourcePt m z) trivial
    ((component f m ≫ embed m).c.app (op ⊤) c)

private theorem readSection_regular (f : formalPlane ⟶ formalPlane) (c : AxisHol.obj (op ⊤))
    (m : ℕ) (z : ℂ) : RegularAt (stage formalPlane m) (p := sourcePt m) (readSection f c m) z :=
  ⟨⊤,(component f m ≫ embed m).c.app (op ⊤) c,Eventually.of_forall fun _ ↦ ⟨trivial,rfl⟩⟩

private theorem readSection_cut (f : formalPlane ⟶ formalPlane) (c : AxisHol.obj (op ⊤))
    {i j : ℕ} (h : i ≤ j) (z : ℂ) :
    cutTo formalPlane (sourceZero z) h (readSection f c j z) = readSection f c i z := by
  have he : arrow formalPlane h ≫ component f j = component f i ≫ arrow formalPlane h :=
    congrArg (fun u ↦ u.hom.left) (f.naturality (homOfLE h))
  have hcomp : arrow formalPlane h ≫ (component f j ≫ embed j) = component f i ≫ embed i := by
    rw [← Category.assoc, he, Category.assoc, embed_natural]
  unfold cutTo readSection
  erw [pull_germ (arrow formalPlane h) (point_arrow formalPlane (sourceZero z) h) (U := ⊤) trivial]
  change (stage formalPlane i).presheaf.germ ⊤ (sourcePt i z) trivial
      (((arrow formalPlane h).c.app (op ⊤)) (((component f j ≫ embed j).c.app (op ⊤)) c)) = _
  let toSection (g : stage formalPlane i ⟶ ambient) : (stage formalPlane i).presheaf.obj (op ⊤) :=
    g.c.app (op ⊤) c
  have hsection := congrArg toSection hcomp
  exact congrArg ((stage formalPlane i).presheaf.germ ⊤ (sourcePt i z) trivial) hsection

private theorem readSection_pull (f : formalPlane ⟶ formalPlane) (c : AxisHol.obj (op ⊤))
    (m : ℕ) (z w : ℂ) (h : ((component f m ≫ embed m).base (sourcePt m z)) = (w,0)) :
    pull (component f m ≫ embed m) h (AxisHol.germ ⊤ (w,0) trivial c) = readSection f c m z := by
  exact pull_germ (component f m ≫ embed m) h (U := ⊤) trivial c

private def horSection : AxisHol.obj (op ⊤) :=
  ofAnalyticOnNhd (U := ⊤) Prod.fst (fun _ _ ↦ analyticAt_fst)

private def verSection : AxisHol.obj (op ⊤) :=
  ofAnalyticOnNhd (U := ⊤) Prod.snd (fun _ _ ↦ analyticAt_snd)

private theorem composite_embed_base (f : formalPlane ⟶ formalPlane) (s : ℂ)
    (hs : ∀ m x, Quotient.axis m ((component f m).base x) = Quotient.axis m x+s)
    (m : ℕ) (z : ℂ) : (component f m ≫ embed m).base (sourcePt m z) = (z+s,0) := by
  change (embed m).base ((component f m).base (sourcePt m z)) = _
  rw [embed_base, hs, sourcePt_axis]

private theorem pull_embed_const {f : formalPlane ⟶ formalPlane} {m : ℕ} {x : stage formalPlane m} {z : ℂ}
    (h : (component f m ≫ embed m).base x = (z,0)) (c : ℂ) :
    pull (component f m ≫ embed m) h (algebraMap ℂ (O z) c) = constAt (formalPlane.obj m) x c := by
  have he : (embed m).base ((component f m).base x) = (z,0) := h
  rw [← pull_comp _ _ rfl he, RingHom.comp_apply, embed_const m he, pull_const (f.app m) rfl]

private theorem readSection_ver_zero (f : formalPlane ⟶ formalPlane) (s : ℂ)
    (hs : ∀ m x, Quotient.axis m ((component f m).base x) = Quotient.axis m x+s) (z : ℂ) :
    readSection f verSection 0 z = 0 := by
  have h := composite_embed_base f s hs 0 z
  have he : (embed 0).base ((component f 0).base (sourcePt 0 z)) = (z+s,0) := h
  rw [← readSection_pull f verSection 0 z (z+s) h, ← pull_comp _ _ rfl he, RingHom.comp_apply]
  change pull (component f 0) rfl (pull (embed 0) he (transverse (z+s))) = 0
  have h0 := (embed_fiber 0 he).2 (transverse (z+s))
  rw [show (0:ℕ)+1 = 1 by decide, pow_one] at h0
  rw [h0.mpr (dvd_refl _), map_zero]

private theorem vertical_read_zero {V : Series} (eV : Entire V) (f : formalPlane ⟶ formalPlane) (s : ℂ)
    (hs : ∀ m x, Quotient.axis m ((component f m).base x) = Quotient.axis m x+s)
    (hV : ∀ m z, sourceProj m z (polynomialGerm eV m z) = readSection f verSection m z) :
    coeff 0 V = 0 := by
  funext z
  have hf : sourceProj 0 z (polynomialGerm eV 0 z) = sourceProj 0 z 0 := by rw [hV, readSection_ver_zero f s hs, map_zero]
  have h := sourceProj_jet_eq hf 0 (by decide)
  have hg : jetOfGerm z (polynomialGerm eV 0 z) = jetAt (polynomialAt 0 V) z :=
    jetOfGerm_eq _ _ (toFilterGerm_germOfContMDiff _ _ le_rfl)
  have hzero : jetOfGerm z 0 = jetAt (fun _ ↦ 0) z :=
    jetOfGerm_eq _ _ (map_zero (toG z))
  rw [hg, hzero, jetAt_zero, jetAt_zero, polynomialAt_zero] at h
  exact h

private theorem horizontal_read_zero {Z : Series} (eZ : Entire Z) (f : formalPlane ⟶ formalPlane) (s : ℂ)
    (hs : ∀ m x, Quotient.axis m ((component f m).base x) = Quotient.axis m x+s)
    (hZ : ∀ m z, sourceProj m z (polynomialGerm eZ m z) = readSection f horSection m z) :
    coeff 0 Z = fun z ↦ z+s := by
  funext z
  let w := z+s
  let A := polynomialGerm eZ 0 z - algebraMap ℂ (O z) w
  let B := horizontal w - algebraMap ℂ (O w) w
  have h := composite_embed_base f s hs 0 z
  have hEq : sourceProj 0 z A = pull (component f 0 ≫ embed 0) h B := by
    change sourceProj 0 z (polynomialGerm eZ 0 z - algebraMap ℂ (O z) w) =
      pull (component f 0 ≫ embed 0) h (horizontal w - algebraMap ℂ (O w) w)
    rw [map_sub,map_sub,hZ,pull_embed_const, sourceProj, embed_const]
    exact congrArg (· - constAt (formalPlane.obj 0) (sourcePt 0 z) w)
      (readSection_pull f horSection 0 z w h).symm
  have hB : ¬ IsUnit B := by
    change ¬ IsUnit (horizontal w - algebraMap ℂ (O w) w)
    rw [isUnit_stalk_iff 𝓘(ℂ, Plane) Plane, map_sub, ev_horiz, ev_const, sub_self]
    simp
  have hA : ¬ IsUnit A := by
    intro hU
    have hu := hU.map (sourceProj 0 z)
    rw [hEq] at hu
    have := pull_local (component f 0 ≫ embed 0) h
    exact hB ((isUnit_map_iff (pull (component f 0 ≫ embed 0) h) B).mp hu)
  have he : ev z A = 0 := not_ne_iff.mp (fun hE ↦ hA
    ((isUnit_stalk_iff 𝓘(ℂ, Plane) Plane _).mpr hE))
  have hg : ev z (polynomialGerm eZ 0 z) = polynomialAt 0 Z (z,0) :=
    eval_eq_of_toFilterGerm_eq (toFilterGerm_germOfContMDiff _ _ le_rfl)
  change ev z (polynomialGerm eZ 0 z - algebraMap ℂ (O z) w) = 0 at he
  rw [map_sub,ev_const,hg,polynomialAt_zero,sub_eq_zero] at he
  exact he


private theorem axisMorphism_embed {Z V : Series} (eZ : Entire Z) (eV : Entire V)
    (hV : coeff 0 V = 0) (m : ℕ) :
    component (axisMorphism eZ eV hV) m ≫ embed m =
      embed m ≫ locallyRingedSpaceHom (planeMap m Z V) (planeMap_md m eZ eV) := by
  let L := map (planeMap_md m eZ eV) (planeMap_le m eZ eV hV)
  change (mapOver (planeMap_md m eZ eV) (planeMap_le m eZ eV hV)).left ≫ embed m =
    embed m ≫ locallyRingedSpaceHom (planeMap m Z V) (planeMap_md m eZ eV)
  rw [mapOver_left]
  change uliftMap.{0} L ≫
      (lower (closedAnalyticSubspace (axisIdeal m)) ≫ ι (axisIdeal m)) =
    (lower (closedAnalyticSubspace (axisIdeal m)) ≫ ι (axisIdeal m)) ≫ _
  rw [← Category.assoc, lower_natural L, Category.assoc, map_comp_ι, Category.assoc]

private theorem pull_ambient_germ {P : Plane → Plane}
    (hP : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω P) {x y : Plane}
    (he : P x = y) (c : Plane → ℂ) (hc : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ) ω c) :
    pull (locallyRingedSpaceHom P hP) (x := x) (y := y) he (germOfContMDiff c hc y) =
      germOfContMDiff (c ∘ P) (hc.comp hP) x := by
  subst y
  change ((locallyRingedSpaceHom P hP).stalkMap x).hom (germOfContMDiff c hc (P x)) = _
  rw [stalkMap_locallyRingedSpaceHom_apply, stalkPrecomp_germOfContMDiff]

private theorem axisMorphism_pull_coordinates {Z V : Series} (eZ : Entire Z) (eV : Entire V)
    (hV : coeff 0 V = 0) (m : ℕ) (z w : ℂ) (hw : coeff 0 Z z = w)
    (h : (component (axisMorphism eZ eV hV) m ≫ embed m).base (sourcePt m z) = (w,0)) :
    let b := component (axisMorphism eZ eV hV) m ≫ embed m
    pull b h (horizontal w) = sourceProj m z (polynomialGerm eZ m z) ∧
    pull b h (transverse w) = sourceProj m z (polynomialGerm eV m z) := by
  subst w
  let P := planeMap m Z V
  have hP : P (z,0) = (coeff 0 Z z,0) := by
    apply Prod.ext (polynomialAt_zero m Z z)
    change polynomialAt m V (z,0) = 0
    rw [polynomialAt_zero, hV]
    rfl
  let A := locallyRingedSpaceHom P (planeMap_md m eZ eV)
  have he := axisMorphism_embed eZ eV hV m
  have eh : (embed m).base (sourcePt m z) = (z,0) :=
    (embed_base m _).trans (congrArg (fun w : ℂ ↦ (w, (0:ℂ))) (sourcePt_axis m z))
  dsimp only
  rw [show (pull (component (axisMorphism eZ eV hV) m ≫ embed m) h) =
      (pull (embed m) eh).comp (pull A hP) by
        refine Eq.trans ?_ (pull_comp (embed m) A eh hP).symm
        congr 1]
  have hH : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ) ω (Prod.fst : Plane → ℂ) :=
    contMDiff_iff_contDiff.mpr contDiff_fst
  have hT : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ) ω (Prod.snd : Plane → ℂ) :=
    contMDiff_iff_contDiff.mpr contDiff_snd
  have hHor : horizontal (coeff 0 Z z) = germOfContMDiff Prod.fst hH (coeff 0 Z z,0) := by
    apply toFilterGerm_nhds_injective
    rw [toG_horiz, toFilterGerm_germOfContMDiff]
  have hVer : transverse (coeff 0 Z z) = germOfContMDiff Prod.snd hT (coeff 0 Z z,0) := by
    apply toFilterGerm_nhds_injective
    rw [toG_vert, toFilterGerm_germOfContMDiff]
  constructor
  · rw [RingHom.comp_apply, hHor, pull_ambient_germ (planeMap_md m eZ eV) hP Prod.fst hH]
    rfl
  · rw [RingHom.comp_apply, hVer, pull_ambient_germ (planeMap_md m eZ eV) hP Prod.snd hT]
    rfl

/-- An endomorphism of the formal plane over a translation has two entire coordinate series. -/
theorem exists_series (f : formalPlane ⟶ formalPlane) (s : ℂ)
    (hs : ∀ m x, Quotient.axis m ((component f m).base x) = Quotient.axis m x+s) :
    ∃ Z V : Series, Entire Z ∧ Entire V ∧ coeff 0 Z = (fun z ↦ z+s) ∧ coeff 0 V = 0 ∧ HasCoordinates f Z V := by
  obtain ⟨Z,eZ,hZ⟩ := exists_series_of_axis_values (readSection f horSection)
    (readSection_regular f horSection) (fun h z ↦ readSection_cut f horSection h z)
  obtain ⟨V,eV,hV⟩ := exists_series_of_axis_values (readSection f verSection)
    (readSection_regular f verSection) (fun h z ↦ readSection_cut f verSection h z)
  have hz₀ := horizontal_read_zero eZ f s hs hZ
  have hv₀ := vertical_read_zero eV f s hs hV
  let g := axisMorphism eZ eV hv₀
  have hg (m : ℕ) (x : stage formalPlane m) :
      Quotient.axis m ((component g m).base x) = Quotient.axis m x+s := by
    have hh := (axisMorphism_hasCoordinates eZ eV hv₀).base_apply m x
    rw [hz₀] at hh
    exact hh
  have he : f = g := by
    apply NatTrans.ext
    funext m
    apply Quotient.cas_ext
    have hBase (x : stage formalPlane m) : (component f m).base x = (component g m).base x :=
      (Quotient.axis m).injective ((hs m x).trans (hg m x).symm)
    apply LocallyRingedSpace.Hom.ext_of_base_pull hBase
    intro x
    have hSurj : Function.Surjective (sourcePt m) := fun x ↦
      ⟨Quotient.axis m x,(Quotient.axis m).injective (sourcePt_axis m _)⟩
    obtain ⟨z,rfl⟩ := hSurj x
    let w := z+s
    let y := (component g m).base (sourcePt m z)
    have hEmbed : (embed m).base y = (w,0) := by
      rw [embed_base]
      change (Quotient.axis m ((component g m).base (sourcePt m z)), 0) = _
      rw [hg, sourcePt_axis]
    have hF := composite_embed_base f s hs m z
    have hG := composite_embed_base g s hg m z
    let A := pull (component f m ≫ embed m) hF
    let B := pull (component g m ≫ embed m) hG
    have hLoc : IsLocalHom A := pull_local _ _
    have hNoeth : IsNoetherianRing (R (stage formalPlane m) (sourcePt m z)) :=
      isNoetherianRing_of_surjective _ _ (sourceProj m z) (sourceProj_surj m z)
    obtain ⟨gh,gv⟩ := axisMorphism_pull_coordinates eZ eV hv₀ m z w (congrFun hz₀ z) hG
    have hAB : A = B := by
      apply rigidity hLoc
      · intro c
        exact (pull_embed_const hF c).trans (pull_embed_const hG c).symm
      · exact (readSection_pull f horSection m z w hF).trans ((hZ m z).symm.trans gh.symm)
      · exact (readSection_pull f verSection m z w hF).trans ((hV m z).symm.trans gv.symm)
    ext u
    obtain ⟨a,rfl⟩ := (embed_fiber m hEmbed).1 u
    have hA : A = (pull (component f m) (hBase (sourcePt m z))).comp (pull (embed m) hEmbed) :=
      (pull_comp _ _ _ _).symm
    have hB : B = (pull (component g m) (x := sourcePt m z) rfl).comp (pull (embed m) hEmbed) :=
      (pull_comp _ _ _ _).symm
    rw [hA,hB] at hAB
    exact DFunLike.congr_fun hAB a
  exact ⟨Z,V,eZ,eV,hz₀,hv₀,he ▸ axisMorphism_hasCoordinates eZ eV hv₀⟩

end FormalNeighborhoods.CylinderCover
