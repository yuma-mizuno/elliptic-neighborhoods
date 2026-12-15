module

public import EllipticNeighborhoods.Projection.Pairing
public import EllipticNeighborhoods.Theta.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Set TopologicalSpace
open scoped Topology Manifold

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {p : Candidate g}
  {W : Opens d.E} {S : Surface d}

private theorem represents_change_restrict_on_image {i j : Patch S} (hW : i.image ≤ j.image)
    {f : Plane → ℂ} {F : Formal S j.image} (hF : Represents j j.mapsTo f F) :
    Represents i i.mapsTo (f ∘ change i j) (restrict hW F) := by
  intro z hz
  obtain ⟨w, hw, hwz⟩ := hW (i.mapsTo hz)
  let P (x : j.image) : Prop :=
    ∃ a : Stalk S x.val,
      underlying S x.val a = ((f ∘ j.e : S.M → ℂ) : Germ (𝓝 (S.ι x.val)) ℂ) ∧
      F.val x = AdicCompletion.of _ _ a
  have hP : P ⟨d.proj w, j.mapsTo hw⟩ := hF w hw
  have e : (⟨d.proj w, j.mapsTo hw⟩ : j.image) = ⟨d.proj z, hW (i.mapsTo hz)⟩ :=
    Subtype.ext hwz
  obtain ⟨a, ha, he⟩ : P ⟨d.proj z, hW (i.mapsTo hz)⟩ := e ▸ hP
  refine ⟨a, ha.trans (Filter.Germ.coe_eq.mpr ?_), he⟩
  filter_upwards [i.e.open_source.mem_nhds (i.src z hz)] with y hy
  change f (j.e y) = f (j.e (i.e.symm (i.e y)))
  rw [i.e.left_inv hy]

private theorem harmonic_cross_mul (hp : IsHarmonic g Ω p) (i j : g.Chart)
    {m : ℕ} {f : g.S.M → ℂ} {u v : Plane → ℂ} (hu : Clears i m f u) (hv : Clears j m f v)
    {U : Formal g.S i.image} {V : Formal g.S j.image}
    (hU : Represents i i.mapsTo u U) (hV : Represents j j.mapsTo v V)
    {z : ℂ} {l : ℤ × ℤ} (hz : z ∈ i.U) (hw : d.shift l z ∈ j.U) :
    (evaluateSeries z (p.T i)) ^ m * evaluateSeries z (p.read V) =
      (evaluateSeries z (p.T j)) ^ m * evaluateSeries z (p.read U) := by
  let k := i.overOpen j.image
  have hi : k.image ≤ i.image := i.overOpen_le_image _
  have hj : k.image ≤ j.image := i.overOpen_le _
  have hz' : z ∈ k.U := ⟨hz, by
    change d.proj z ∈ j.image
    rw [← d.proj_shift l z]
    exact j.mapsTo hw⟩
  have hz'' : z ∈ lifts d k.image := k.mapsTo hz'
  have hu' : Clears k m f u :=
    ⟨hu.1.mono fun _ hx ↦ ⟨hx.1.1, hx.2⟩, fun t ht ↦ hu.2 t ht.1⟩
  have hTi : Represents k k.mapsTo Prod.snd (restrict hi i.fiberSection) :=
    fun t ht ↦ i.fiberRep t ht.1
  have hUi : Represents k k.mapsTo u (restrict hi U) := fun t ht ↦ hU t ht.1
  have hTj := represents_change_restrict_on_image hj j.fiberRep
  have hVj := represents_change_restrict_on_image hj hV
  have he (t : ℂ) (ht : t ∈ k.U) :
      Prod.snd ^ m * (v ∘ change k j) =ᶠ[𝓝 (t, 0)] (Prod.snd ∘ change k j) ^ m * u := by
    obtain ⟨w, hw, hpw⟩ := ht.2
    obtain ⟨l, rfl⟩ := d.exists_shift_of_proj_eq hpw.symm
    exact clears_transition_mul ht hw hu' hv
  have heq := represents_unique rfl (represents_congr he ((hTi.pow m).mul hVj))
    ((hTj.pow m).mul hUi)
  have heval := congrArg (fun G : Formal g.S k.image ↦ evaluateSeries z (p.read G)) heq
  rw [eval_read_mul p hz'', eval_read_mul p hz'', eval_read_pow p hz'', eval_read_pow p hz''] at heval
  simp only [eval_read_restrict hp hi _ hz'', eval_read_restrict hp hj _ hz''] at heval
  exact heval

private theorem eval_read_deck (hp : IsHarmonic g Ω p) (F : Formal g.S W) (l : ℤ × ℤ)
    {z : ℂ} (hz : z ∈ lifts d W) :
    rescale (d.factor l z) (evaluateSeries (d.shift l z) (p.read F)) =
      evaluateSeries z (p.read F) := by
  ext j
  rw [coeff_rescale, coeff_evaluateSeries, coeff_evaluateSeries]
  exact hp.deck F j l hz

/-- The numerators of the harmonic expansion have total normal weight equal to their pole bound.
In coefficient (j), the normal automorphy exponent is therefore (m-j). -/
theorem HarmonicExpansion.deck (hp : IsHarmonic g Ω p)
    {m : ℕ} {a : Am g.S m} {F : Series} (hF : HarmonicExpansion g p a F)
    (l : ℤ × ℤ) (z : ℂ) (k : ℕ) :
    d.factor l z ^ k * coeff k F (d.shift l z) = d.factor l z ^ m * coeff k F z := by
  let w := d.shift l z
  let γ := d.factor l z
  obtain ⟨i, hz⟩ := patch_cover g.S z
  obtain ⟨j, hw⟩ := patch_cover g.S w
  obtain ⟨f, hf, he⟩ := a.property
  obtain ⟨u, hu⟩ := he i
  obtain ⟨v, hv⟩ := he j
  obtain ⟨U, hU, -⟩ := represents_existsUnique i hu.1
  obtain ⟨V, hV, -⟩ := represents_existsUnique j hv.1
  have hRi : evaluateSeries z (p.read U) = (evaluateSeries z (p.R i)) ^ m * evaluateSeries z F := by
    rw [← map_pow, ← map_mul]
    ext n
    rw [coeff_evaluateSeries, coeff_evaluateSeries, hF.chart_eq i ⟨f, hf, hu⟩ hU z hz n]
  have hRj : evaluateSeries w (p.read V) = (evaluateSeries w (p.R j)) ^ m * evaluateSeries w F := by
    rw [← map_pow, ← map_mul]
    ext n
    rw [coeff_evaluateSeries, coeff_evaluateSeries, hF.chart_eq j ⟨f, hf, hv⟩ hV w hw n]
  have hzj : z ∈ lifts d j.image := by
    change d.proj z ∈ j.image
    rw [← d.proj_shift l z]
    exact j.mapsTo hw
  have hcross := harmonic_cross_mul hp i j hu hv hU hV hz hw
  change (evaluateSeries z (p.T i)) ^ m * evaluateSeries z (p.read V) =
    (evaluateSeries z (p.read j.fiberSection)) ^ m * evaluateSeries z (p.read U) at hcross
  rw [← eval_read_deck hp V l hzj, ← eval_read_deck hp j.fiberSection l hzj,
    hRi, show d.shift l z = w from rfl, hRj, eval_T_eq_X_mul_R hp i hz,
    show p.read j.fiberSection = p.T j from rfl, eval_T_eq_X_mul_R hp j hw] at hcross
  simp only [show d.factor l z = γ from rfl, map_mul, map_pow, rescale_X, mul_pow] at hcross
  let A := evaluateSeries z (p.R i)
  let B := rescale γ (evaluateSeries w (p.R j))
  have hA : A ≠ 0 := eval_R_ne_zero hp i hz
  have hB : B ≠ 0 := by
    intro he
    have hc := congrArg (coeff 0) he
    rw [coeff_rescale, pow_zero, one_mul, coeff_evaluateSeries, map_zero] at hc
    exact eval_R_constant_ne_zero hp j hw (by
      rwa [← coeff_zero_eq_constantCoeff_apply, coeff_evaluateSeries])
  have heq : (X : ℂ⟦X⟧) ^ m * A ^ m * B ^ m * rescale γ (evaluateSeries w F) =
      (X : ℂ⟦X⟧) ^ m * A ^ m * B ^ m * (C γ ^ m * evaluateSeries z F) := by
    change (X : ℂ⟦X⟧) ^ m * A ^ m * (B ^ m * rescale γ (evaluateSeries w F)) =
      C γ ^ m * X ^ m * B ^ m * (A ^ m * evaluateSeries z F) at hcross
    calc
      _ = (X : ℂ⟦X⟧) ^ m * A ^ m * (B ^ m * rescale γ (evaluateSeries w F)) := by ring
      _ = _ := hcross
      _ = _ := by ring
  have heq' := mul_left_cancel₀ (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hA)) (pow_ne_zero _ hB)) heq
  have hc := congrArg (coeff k) heq'
  rw [coeff_rescale, ← map_pow C, coeff_C_mul, coeff_evaluateSeries, coeff_evaluateSeries] at hc
  exact hc

/-- In the coefficient that becomes the Laurent constant term, a product with any descended
series has zero total normal weight. -/
theorem HarmonicExpansion.deck_mul_top (hp : IsHarmonic g Ω p)
    {m : ℕ} {a : Am g.S m} {F : Series} (hF : HarmonicExpansion g p a F)
    {A : Series} (hA : ∀ l, deckPull d l A = A) (l : ℤ × ℤ) (z : ℂ) :
    coeff m (A * F) (d.shift l z) = coeff m (A * F) z := by
  let γ := d.factor l z
  let w := d.shift l z
  have hγ : γ ≠ 0 := TauCeti.thetaFactor_ne_zero _ _ _
  apply mul_left_cancel₀ (pow_ne_zero m hγ)
  rw [coeff_mul, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hAk := congrFun (congrArg (coeff q.1) (hA l)) z
  have hFk := hF.deck hp l z q.2
  have hm := Finset.mem_antidiagonal.mp hq
  change γ ^ m * (coeff q.1 A w * coeff q.2 F w) =
    γ ^ m * (coeff q.1 A z * coeff q.2 F z)
  rw [← hm, pow_add]
  rw [← hm, pow_add] at hFk
  rw [deckPull, coeff_mk] at hAk
  change γ ^ q.1 * coeff q.1 A w = coeff q.1 A z at hAk
  change γ ^ q.2 * coeff q.2 F w = γ ^ q.1 * γ ^ q.2 * coeff q.2 F z at hFk
  calc
    _ = (γ ^ q.1 * coeff q.1 A w) * (γ ^ q.2 * coeff q.2 F w) := by ring
    _ = _ := by rw [hAk, hFk]; ring

theorem HarmonicExpansion.periodic_mul_top (hp : IsHarmonic g Ω p)
    {m : ℕ} {a : Am g.S m} {F : Series} (hF : HarmonicExpansion g p a F)
    {A : Series} (hA : ∀ l, deckPull d l A = A) :
    Function.Periodic (coeff m (A * F)) 1 ∧ Function.Periodic (coeff m (A * F)) d.τ := by
  constructor
  · intro z
    simpa [Data.shift] using hF.deck_mul_top hp hA (1, 0) z
  · intro z
    simpa [Data.shift] using hF.deck_mul_top hp hA (0, 1) z

/-- The torus mean of a function with both lattice periods may be taken over any translate
of the marked period rectangle. -/
theorem torusMean_eq_translated_rectangle (d : Data) {f : ℂ → ℂ}
    (h₁ : Function.Periodic f 1) (hτ : Function.Periodic f d.τ) (r₀ s₀ : ℝ) :
    torusMean d f = ∫ s in s₀..s₀ + 1, ∫ r in r₀..r₀ + 1, f (r + s * d.τ) := by
  let I (s : ℝ) := ∫ r in r₀..r₀ + 1, f (r + s * d.τ)
  have hp (s : ℝ) : Function.Periodic (fun r : ℝ ↦ f (r + s * d.τ)) 1 := by
    intro r
    change f (((r + 1 : ℝ) : ℂ) + s * d.τ) = _
    push_cast
    rw [add_right_comm, h₁]
  have hI : Function.Periodic I 1 := by
    intro s
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    push_cast
    rw [add_mul, one_mul, ← add_assoc, hτ]
  have e (s : ℝ) : (∫ r in (0 : ℝ)..1, f (r + s * d.τ)) = I s := by
    simpa only [zero_add] using (hp s).intervalIntegral_add_eq 0 r₀
  simp_rw [torusMean, e]
  simpa only [zero_add] using hI.intervalIntegral_add_eq 0 s₀

end EllipticNeighborhoods
