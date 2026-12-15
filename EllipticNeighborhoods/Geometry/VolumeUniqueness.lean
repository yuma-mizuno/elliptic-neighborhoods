module

public import EllipticNeighborhoods.Geometry.LogVolume
import TauCeti.Analysis.Analytic.Hadamard
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Separated
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Uniqueness of a normalized logarithmic volume by transverse order. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter TopologicalSpace TauCeti.holomorphicStructureSheaf
open scoped Topology Manifold ContDiff

variable {d : Data} {g : BoundaryGerm d}

def conormal (g : BoundaryGerm d) (i : g.Chart) (z : ℂ) : ℂ :=
  (TauCeti.holomorphicGerms.exists_ofFun_eq (g.c i)).choose z

theorem conormal_eq (g : BoundaryGerm d) (i : g.Chart) {z : ℂ} (hz : z ∈ i.U) :
    conormal g i z = TauCeti.holomorphicGerms.eval z hz (g.c i) := by
  obtain ⟨hf, e⟩ := (TauCeti.holomorphicGerms.exists_ofFun_eq (g.c i)).choose_spec
  exact (TauCeti.holomorphicGerms.eval_ofFun z hz _ hf).symm.trans
    (congrArg (TauCeti.holomorphicGerms.eval z hz) e)

theorem conormal_analytic (g : BoundaryGerm d) (i : g.Chart) :
    AnalyticOnNhd ℂ (conormal g i) i.U :=
  (TauCeti.holomorphicGerms.exists_ofFun_eq (g.c i)).choose_spec.choose

private theorem differential_at (g : BoundaryGerm d) (i : g.Chart) {z : ℂ} (hz : z ∈ i.U)
    {x : d.E} (hx : d.proj z = x) (v : TangentSpace 𝓘(ℂ, Plane) (g.S.ι x)) :
    (mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) i.e (g.S.ι x) v).2 =
      conormal g i z * g.mark x z hx (g.S.ι.isImmersion.normalClass x (by simp) v) := by
  subst x
  rw [conormal_eq g i hz]
  exact g.differential _ _ _ _

theorem change_jac_factor (g : BoundaryGerm d) (i j : g.Chart) (l : ℤ × ℤ)
    (z : ℂ) (hi : z ∈ i.U) (hj : d.shift l z ∈ j.U) :
    jac (change i j) (z, 0) * conormal g i z = conormal g j (d.shift l z) * d.factor l z := by
  let y := g.S.ι (d.proj z)
  have he : change i j ∘ i.e =ᶠ[𝓝 y] j.e :=
    (i.e.eventually_left_inverse (i.src z hi)).mono fun _ e ↦ congrArg j.e e
  have ha : AnalyticAt ℂ (change i j) (i.e y) := by
    rw [show i.e y = (z, 0) from i.axis z hi]
    exact change_analytic i j l z hi hj
  have e := he.mfderiv_eq (I := 𝓘(ℂ, Plane)) (I' := 𝓘(ℂ, Plane))
  rw [mfderiv_comp y (contMDiffAt_iff_contDiffAt.mpr (ha.contDiffAt (n := ω))
    |>.mdifferentiableAt (by simp)) (i.mdifferentiable.mdifferentiableAt (i.src z hi)),
    mfderiv_eq_fderiv] at e
  have eq : fderiv ℂ (change i j) (i.e y)
      (mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) i.e y (i.vertical hi)) =
      mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) j.e y (i.vertical hi) :=
    DFunLike.congr_fun e (i.vertical hi)
  unfold y at eq
  erw [i.deriv_vertical hi, i.axis z hi] at eq
  have ev := differential_at g i hi rfl (i.vertical hi)
  rw [i.deriv_vertical hi] at ev
  change (1 : ℂ) = _ at ev
  unfold jac
  rw [change_deriv_axis i j l z hi hj, eq]
  simp only [one_mul, zero_mul, sub_zero]
  rw [differential_at g j hj (d.proj_shift l z), g.equivariant _ z l rfl,
    mul_assoc, mul_assoc, mul_comm _ (conormal g i z), ← ev, mul_one]

/-- Divisibility in the analytic local ring at an axis point. -/
def DivAt (m : ℕ) (f : Plane → ℂ) (z : ℂ) (a : Plane → ℂ) : Prop :=
  AnalyticAt ℂ a (z, 0) ∧ ∀ᶠ p in 𝓝 (z, (0 : ℂ)), f p = p.2 ^ m * a p

theorem DivAt.value {m : ℕ} {f a b : Plane → ℂ} {z : ℂ}
    (ha : DivAt m f z a) (hb : DivAt m f z b) : a (z, 0) = b (z, 0) := by
  have hc : Tendsto (fun v : ℂ ↦ (z, v)) (𝓝[≠] 0) (𝓝 (z, 0)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  apply tendsto_nhds_unique_of_eventuallyEq (ha.1.continuousAt.tendsto.comp hc)
    (hb.1.continuousAt.tendsto.comp hc)
  filter_upwards [self_mem_nhdsWithin, hc.eventually ha.2, hc.eventually hb.2] with v hv h₁ h₂
  exact mul_left_cancel₀ (pow_ne_zero m (show v ≠ 0 from hv)) (h₁.symm.trans h₂)

theorem DivAt.nearby {m : ℕ} {f a : Plane → ℂ} {z : ℂ}
    (ha : DivAt m f z a) : ∀ᶠ w in 𝓝 z, DivAt m f w a := by
  have hc : Tendsto (fun w : ℂ ↦ (w, (0 : ℂ))) (𝓝 z) (𝓝 (z, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact hc.eventually (ha.1.eventually_analyticAt.and ha.2.eventually_nhds)

theorem DivAt.succ {m : ℕ} {f a : Plane → ℂ} {z : ℂ} (ha : DivAt m f z a)
    (hz : ∀ᶠ w in 𝓝 z, a (w, 0) = 0) : ∃ b, DivAt (m + 1) f z b := by
  obtain ⟨b, hb, he⟩ := ha.1.exists_eventuallyEq_sub_smul hz
  refine ⟨b, hb, ?_⟩
  filter_upwards [ha.2, he] with p hp h
  rw [hp, h, sub_zero, smul_eq_mul, pow_succ, mul_assoc]

theorem eq_zero_of_all_divAt {f : Plane → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f (z, 0))
    (h : ∀ m : ℕ, ∃ a, DivAt m f z a) : f =ᶠ[𝓝 (z, 0)] 0 := by
  obtain ⟨s, hs⟩ := exists_toFilterGerm_eq_of_analyticAt hf
  obtain ⟨t, ht⟩ := exists_toFilterGerm_eq_of_analyticAt
    (show AnalyticAt ℂ (Prod.snd : Plane → ℂ) (z, 0) from analyticAt_snd)
  let I := RingHom.ker (eval 𝓘(ℂ, Plane) Plane (z, 0))
  have hm : t ∈ I := RingHom.mem_ker.mpr (eval_eq_of_toFilterGerm_eq (ht _ le_rfl))
  have hzero : s = 0 := by
    apply Ideal.mem_bot.mp
    rw [← iInf_pow_ker_eval_eq_bot_of_omega (E := Plane) (z, (0 : ℂ)), Ideal.mem_iInf]
    intro m
    obtain ⟨a, ha, he⟩ := h m
    obtain ⟨u, hu⟩ := exists_toFilterGerm_eq_of_analyticAt ha
    have e : s = t ^ m * u := by
      apply toFilterGerm_nhds_injective (z, (0 : ℂ))
      rw [hs _ le_rfl, map_mul, map_pow, ht _ le_rfl, hu _ le_rfl, ← Germ.coe_pow,
        ← Germ.coe_mul, Germ.coe_eq]
      exact he
    rw [e]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hm m)
  have he := hs _ le_rfl
  rw [hzero, map_zero, ← Germ.coe_zero, Germ.coe_eq] at he
  exact he.symm

private theorem leading_transition {i j : g.Chart} {l : ℤ × ℤ} {z : ℂ}
    (hi : z ∈ i.U) (hj : d.shift l z ∈ j.U)
    {m : ℕ} {a b f k : Plane → ℂ} (ha : DivAt m f z a) (hb : DivAt m k (d.shift l z) b)
    (h : ∀ᶠ p in 𝓝 (z, (0 : ℂ)), p.2 * k (change i j p) * jac (change i j) p =
      (change i j p).2 * f p) :
    d.factor l z ^ m * (b (d.shift l z, 0) * conormal g j (d.shift l z) ^ m) =
      a (z, 0) * conormal g i z ^ m := by
  let F := change i j
  let J := jac F (z, 0)
  have hf := change_analytic i j l z hi hj
  have he := change_axis i j l z hi hj
  have hjac : J = (fderiv ℂ F (z, 0) (0, 1)).2 := by
    unfold J F jac
    rw [change_deriv_axis i j l z hi hj]
    simp
  have hn : J ≠ 0 := by
    have hs := j.src _ hj
    rw [d.proj_shift] at hs
    simpa only [i.axis z hi] using change_jac_ne_zero i j (i.src z hi) hs
  have hv := (hasDerivAt_const (0 : ℂ) z).prodMk (hasDerivAt_id' (0 : ℂ))
  have hd := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hv
  have hder : HasDerivAt (fun v ↦ (F (z, v)).2) J 0 := by
    rw [hjac]
    exact (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hd
  have hs : Tendsto (fun v : ℂ ↦ (F (z, v)).2 / v) (𝓝[≠] 0) (𝓝 J) := by
    simpa only [slope_def_field, F, he, sub_zero, show slope (fun v ↦ (F (z, v)).2) 0 =
      (fun v ↦ slope (fun t ↦ (F (z, t)).2) 0 v) from rfl] using
      (hasDerivAt_iff_tendsto_slope.mp hder)
  have hc : Tendsto (fun v : ℂ ↦ (z, v)) (𝓝[≠] 0) (𝓝 (z, 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds hv.continuousAt
  have hd' : Tendsto (fun v : ℂ ↦ F (z, v)) (𝓝[≠] 0) (𝓝 (d.shift l z, 0)) :=
    he ▸ hf.continuousAt.tendsto.comp hc
  have eq : J ^ m * b (d.shift l z, 0) * J = J * a (z, 0) := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (((hs.pow m).mul (hb.1.continuousAt.tendsto.comp hd')).mul
        ((jac_analytic hf).continuousAt.tendsto.comp hc))
      (hs.mul (ha.1.continuousAt.tendsto.comp hc))
    filter_upwards [self_mem_nhdsWithin, hc.eventually h, hc.eventually ha.2, hd'.eventually hb.2]
      with v hv' hp h₁ h₂
    have hv0 : v ≠ 0 := hv'
    change v * k (F (z, v)) * jac F (z, v) = (F (z, v)).2 * f (z, v) at hp
    rw [h₁, h₂] at hp
    change ((F (z, v)).2 / v) ^ m * b (F (z, v)) * jac F (z, v) =
      (F (z, v)).2 / v * a (z, v)
    rw [div_pow]
    field_simp
    linear_combination hp
  rw [mul_comm J (a _)] at eq
  have e := mul_right_cancel₀ hn eq
  have hjf : J * conormal g i z = conormal g j (d.shift l z) * d.factor l z :=
    change_jac_factor g i j l z hi hj
  rw [← e, mul_comm (d.factor l z ^ m), mul_assoc, ← mul_pow, ← hjf, mul_pow]
  ring

/-- A logarithmic volume with zero residue vanishes as an analytic germ.
At the first possible order the transition reduces to the negative normal power. -/
theorem zero_of_log_gluing (g : BoundaryGerm d) (f : g.Chart → Plane → ℂ)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (axis i.U))
    (hzero : ∀ i z, z ∈ i.U → f i (z, 0) = 0)
    (he : ∀ (i j : g.Chart) (l : ℤ × ℤ) (z : ℂ), z ∈ i.U → d.shift l z ∈ j.U →
      ∀ᶠ p in 𝓝 (z, (0 : ℂ)), p.2 * f j (change i j p) * jac (change i j) p =
        (change i j p).2 * f i p) :
    ∀ i, f i =ᶠ[𝓝ˢ (axis i.U)] 0 := by
  have div (m : ℕ) (i : g.Chart) (z : ℂ) (hz : z ∈ i.U) : ∃ a, DivAt m (f i) z a := by
    induction m generalizing i z with
    | zero =>
      exact ⟨f i, hf i _ ⟨hz, rfl⟩, Eventually.of_forall fun _ ↦ by simp⟩
    | succ m ih =>
      choose b hb using patch_cover g.S
      choose a ha using fun w ↦ ih (b w) w (hb w)
      let A : ℂ → ℂ := fun w ↦ a w (w, 0) * conormal g (b w) w ^ m
      have evalAt (j : g.Chart) (w : ℂ) (hw : w ∈ j.U) (q : Plane → ℂ)
          (hq : DivAt m (f j) w q) : A w = q (w, 0) * conormal g j w ^ m := by
        have hshift : d.shift (0, 0) w = w := by simp [Data.shift]
        have h₁ : d.shift (0, 0) w ∈ (b w).U := hshift.symm ▸ hb w
        have h₂ : DivAt m (f (b w)) (d.shift (0, 0) w) (a w) := by rw [hshift]; exact ha w
        have H := leading_transition (g := g) hw h₁ hq h₂ (he j (b w) _ _ hw h₁)
        simpa [A, hshift, Data.factor, TauCeti.thetaFactor_zero_zero] using H
      have hA : Differentiable ℂ A := by
        intro w
        have H := ((ha w).1.curry_left.mul ((conormal_analytic g (b w) w (hb w)).pow m))
        apply H.differentiableAt.congr_of_eventuallyEq
        filter_upwards [(b w).U.isOpen.eventually_mem (hb w), (ha w).nearby] with y hy hy'
        exact evalAt _ y hy _ hy'
      have law : CoefficientLaw d m A := fun l w ↦
        leading_transition (g := g) (hb w) (hb (d.shift l w)) (ha w) (ha _)
          (he _ _ l w (hb w) (hb _))
      have hvan : A = 0 := by
        rcases m.eq_zero_or_pos with hm | hm
        · funext w
          have H := (ha w).2.self_of_nhds
          rw [hm, pow_zero, one_mul, hzero _ _ (hb w)] at H
          simp [A, ← H]
        · exact normalD_global_zero hm (hA.restrictScalars ℝ) law (funext fun w ↦
            (normalD_eq_zero_iff d.hτ ((hA.restrictScalars ℝ) w)).mpr (hA w))
      obtain ⟨q, hq⟩ := ih i z hz
      apply hq.succ
      filter_upwards [i.U.isOpen.eventually_mem hz, hq.nearby] with w hw hw'
      have hval := evalAt i w hw q hw'
      rw [hvan, Pi.zero_apply, conormal_eq g i hw] at hval
      exact (mul_eq_zero.mp hval.symm).resolve_right (pow_ne_zero _ (conormal_ne_zero g i hw))
  intro i
  apply eventually_nhdsSet_iff_forall.mpr
  rintro ⟨z, v⟩ ⟨hz, hv⟩
  change v = 0 at hv
  subst v
  exact eq_zero_of_all_divAt (hf i _ ⟨hz, rfl⟩) (fun m ↦ div m i z hz)

theorem normalizedOmega_unique {Ω Ω' : Volume g.S}
    (h : Normalized g Ω) (h' : Normalized g Ω') : Ω = Ω' := by
  have H := zero_of_log_gluing g (fun i ↦ rep (Ω i).val - rep (Ω' i).val)
    (fun _ ↦ (analyticOnNhd_rep _).sub (analyticOnNhd_rep _))
    (fun i z hz ↦ by
      rw [Pi.sub_apply, rep_eq_residue _ hz, rep_eq_residue _ hz, h.2, h'.2, sub_self])
    (fun i j l z hi hj ↦ by
      filter_upwards [h.1 i j l z hi hj, h'.1 i j l z hi hj] with p hp hp'
      simp only [Pi.sub_apply, mul_sub, sub_mul, hp, hp'])
  funext i
  apply Units.ext
  have e : rep (Ω i).val =ᶠ[𝓝ˢ (axis i.U)] rep (Ω' i).val :=
    (H i).mono fun _ he ↦ sub_eq_zero.mp he
  have eq := (TauCeti.holomorphicGerms.ofFun_eq_iff (analyticOnNhd_rep _)
    (analyticOnNhd_rep _)).mpr e
  rwa [rep_spec, rep_spec] at eq

theorem existsUnique_normalized (g : BoundaryGerm d) : ∃! Ω, Normalized g Ω := by
  obtain ⟨Ω, hΩ⟩ := normalizedOmega_exists g
  exact ⟨Ω, hΩ, fun _ h ↦ normalizedOmega_unique h hΩ⟩

end EllipticNeighborhoods
