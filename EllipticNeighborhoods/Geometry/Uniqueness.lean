module

public import EllipticNeighborhoods.Geometry.RigidityStep
public import EllipticNeighborhoods.HarmonicCoordinates

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter TopologicalSpace Series
open scoped Topology ContDiff Manifold

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {p q : Candidate g}
  {W : Opens d.E} {z : ℂ} {m : ℕ}


namespace Rigidity


def Substitutes (p : Candidate g) : Prop :=
  ∀ (i : g.Chart) (F : Formal g.S i.image),
    sameOn i.U (p.read F) (pull (p.Z i) (p.T i) (i.readChart F))

structure MatchAt (p q : Candidate g) (m : ℕ) : Prop where
  pos : 0 < m
  potential : EqBelow m (readGlobal p.A) (readGlobal q.A)
  base : ∀ i : g.Chart, ∀ w ∈ i.U, AgreeBelow w m (p.Z i) (q.Z i)
  fiber : ∀ i : g.Chart, ∀ w ∈ i.U, AgreeBelow w (m+1) (p.T i) (q.T i)

def delta (p q : Candidate g) (m : ℕ) (i : g.Chart) := coeff m (p.Z i) - coeff m (q.Z i)

variable (hp : IsHarmonic g Ω p) (hq : IsHarmonic g Ω q)
  (sp : Substitutes p) (sq : Substitutes q)

include hp hq in
theorem initial : MatchAt p q 1 where
  pos := Nat.zero_lt_one
  potential := by
    intro k hk
    obtain rfl : k = 0 := by omega
    rw [hp.positive, hq.positive]
  base i w hw := by
    intro k hk
    obtain rfl : k = 0 := by omega
    rw [hp.Z_zero i hw, hq.Z_zero i hw]
  fiber i w hw := by
    intro k hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [hp.T_zero i hw, hq.T_zero i hw]
    · rw [(hp.chart i).1 w hw, (hq.chart i).1 w hw]

include hp sp in
theorem base_shift (i j : g.Chart) (hij : i.image ≤ j.image) (l : ℤ × ℤ)
    (hz : z ∈ i.U) (hw : d.shift l z ∈ j.U) :
    coeff 0 (i.readChart (restrict hij j.baseSection)) z = d.shift l z := by
  have he := sp i (restrict hij j.baseSection) z hz 0
  rw [coeff_zero_pull, hp.Z_zero i hz] at he
  have hz' : z ∈ lifts d i.image := i.mapsTo hz
  have hz'' : z ∈ lifts d j.image := hij (i.mapsTo hz)
  have hd := hp.deck j.baseSection 0 l hz''
  rw [pow_zero, one_mul] at hd
  exact he.symm.trans ((hp.compatible _ _ hij j.baseSection z hz' 0).trans
    (hd.symm.trans (hp.Z_zero j hw)))

include hp hq sp sq
theorem nested (h : MatchAt p q m) (i j : g.Chart) (hij : i.image ≤ j.image) (l : ℤ × ℤ)
    (hz : z ∈ i.U) (hw : d.shift l z ∈ j.U) :
    d.factor l z ^ m * delta p q m j (d.shift l z) = delta p q m i z := by
  let F := restrict hij j.baseSection
  have hc : Continuous (d.shift l) := by unfold Data.shift; fun_prop
  have he : coeff 0 (i.readChart F) =ᶠ[𝓝 z] d.shift l := by
    filter_upwards [i.U.isOpen.mem_nhds hz, hc.continuousAt.eventually (j.U.isOpen.eventually_mem hw)]
      with w hi hj using base_shift hp sp i j hij l hi hj
  have hd : deriv (coeff 0 (i.readChart F)) z = 1 := by
    rw [he.deriv_eq]
    unfold Data.shift
    simp
  have hz' : z ∈ lifts d i.image := i.mapsTo hz
  have hz'' : z ∈ lifts d j.image := hij (i.mapsTo hz)
  have a : coeff m (p.Z j) z = coeff m (pull (p.Z i) (p.T i) (i.readChart F)) z :=
    (hp.compatible _ _ hij j.baseSection z hz' m).symm.trans (sp i F z hz m)
  have b : coeff m (q.Z j) z = coeff m (pull (q.Z i) (q.T i) (i.readChart F)) z :=
    (hq.compatible _ _ hij j.baseSection z hz' m).symm.trans (sq i F z hz m)
  have ap : d.factor l z ^ m * coeff m (p.Z j) (d.shift l z) = coeff m (p.Z j) z :=
    hp.deck j.baseSection m l hz''
  have aq : d.factor l z ^ m * coeff m (q.Z j) (d.shift l z) = coeff m (q.Z j) z :=
    hq.deck j.baseSection m l hz''
  rw [delta, delta, Pi.sub_apply, Pi.sub_apply, mul_sub, ap, aq, a, b,
    coeff_pull_diff h.pos (h.base i z hz) (h.fiber i z hz) (hq.T_zero i hz),
    hq.Z_zero i hz, hd, one_mul]

theorem overlap (h : MatchAt p q m) (i j : g.Chart) (l : ℤ × ℤ)
    (hz : z ∈ i.U) (hw : d.shift l z ∈ j.U) :
    d.factor l z ^ m * delta p q m j (d.shift l z) = delta p q m i z := by
  have hj : d.proj z ∈ j.image := by rw [← d.proj_shift l z]; exact j.mapsTo hw
  have hk : z ∈ (i.overOpen j.image).U := ⟨hz, hj⟩
  have hi : d.shift (0,0) z ∈ i.U := by simpa [Data.shift] using hz
  have e := nested hp hq sp sq h _ i (i.overOpen_le_image j.image) _ hk hi
  rw [nested hp hq sp sq h _ j (i.overOpen_le j.image) _ hk hw, ← e]
  simp [Data.shift, Data.factor]


theorem leading_base_global (h : MatchAt p q m) :
    ∃ f : ℂ → ℂ, ContDiff ℝ 1 f ∧ CoefficientLaw d m f ∧
      (∀ i : g.Chart, ∀ w ∈ i.U, f w = delta p q m i w) ∧
      ∀ w, normalD d.τ f w =
        -(m : ℂ) * (coeff m (readGlobal p.A) - coeff m (readGlobal q.A)) w := by
  choose i hi using patch_cover g.S
  let f := fun w ↦ delta p q m (i w) w
  have he (j : g.Chart) (w : ℂ) (hw : w ∈ j.U) : f w = delta p q m j w := by
    have e := overlap hp hq sp sq h j (i w) (0,0) hw
      (by simpa [Data.shift] using hi w)
    simpa [Data.shift, Data.factor] using e
  have near (w : ℂ) : f =ᶠ[𝓝 w] delta p q m (i w) :=
    ((i w).U.isOpen.eventually_mem (hi w)).mono (he (i w))
  refine ⟨f, ?_, ?_, he, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro w
    have hw : w ∈ lifts d (i w).image := (i w).mapsTo (hi w)
    exact (((hp.smooth (i w).baseSection m hw).sub
      (hq.smooth (i w).baseSection m hw)).of_le (by simp)).congr_of_eventuallyEq (near w)
  · intro l w
    exact overlap hp hq sp sq h (i w) (i (d.shift l w)) l (hi w) (hi _)
  · intro w
    rw [← kernel_difference hp hq (i w) (hi w) h.potential (h.base (i w))]
    simp only [normalD, TauCeti.conjWirtingerDeriv_apply, (near w).fderiv_eq, delta]

theorem kill_base (h : MatchAt p q m) :
    EqBelow (m+1) (readGlobal p.A) (readGlobal q.A) ∧
      ∀ i : g.Chart, ∀ w ∈ i.U, AgreeBelow w (m+1) (p.Z i) (q.Z i) := by
  obtain ⟨f, hf, hfd, he, hD⟩ := leading_base_global hp hq sp sq h
  let B := coeff m (readGlobal p.A) - coeff m (readGlobal q.A)
  have hB : ContDiff ℝ 1 B :=
    ((smooth_readGlobal p.A m).sub (smooth_readGlobal q.A m)).of_le (by simp)
  have hd : CoefficientLaw d m B := by
    intro l w
    rw [show B = _ - _ from rfl, Pi.sub_apply, Pi.sub_apply, mul_sub,
      CoefficientLaw.readGlobal p.A m l w, CoefficientLaw.readGlobal q.A m l w]
  obtain ⟨hf0, hB0⟩ := harmonic_exact_zero h.pos hf hB hfd hd hD (nabla_difference hp hq m)
  constructor
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl | rfl
    · exact h.potential k hl
    · exact sub_eq_zero.mp hB0
  · intro i w hw k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl | rfl
    · exact h.base i w hw k hl
    · exact sub_eq_zero.mp ((he i w hw).symm.trans (congrFun hf0 w))

omit hp hq in
theorem sections_agree (i : g.Chart) (hz : z ∈ i.U) (hm : 0 < m)
    (hZ : AgreeBelow z m (p.Z i) (q.Z i)) (hT : AgreeBelow z m (p.T i) (q.T i))
    (F : Formal g.S i.image) : AgreeBelow z m (p.read F) (q.read F) := by
  intro k hk
  rw [sp i F z hz k, sq i F z hz k]
  exact AgreeBelow.pull hm hZ hT _ k hk

theorem advance (hΩ : Normalized g Ω) (h : MatchAt p q m) : MatchAt p q (m+1) := by
  obtain ⟨ha, hb⟩ := kill_base hp hq sp sq h
  refine ⟨Nat.succ_pos _, ha, hb, ?_⟩
  intro i w hw k hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl | rfl
  · exact h.fiber i w hw k hl
  · exact fiber_step hp hq hΩ i hw h.pos (hb i) (h.fiber i)
      (sections_agree sp sq i hw (Nat.succ_pos _) (hb i w hw) (h.fiber i w hw) _)

theorem all_orders (hΩ : Normalized g Ω) (m : ℕ) : MatchAt p q (m+1) := by
  induction m with
  | zero => exact initial hp hq
  | succ m ih => exact advance hp hq sp sq hΩ ih

theorem unique (hΩ : Normalized g Ω) : p = q := by
  have hall := all_orders hp hq sp sq hΩ
  have ha : p.A = q.A :=
    readGlobal_injective (PowerSeries.ext fun m ↦ (hall m).potential m (Nat.lt_succ_self m))
  have he : p.φ = q.φ := by
    funext V
    apply AlgHom.ext
    intro F
    ext k z
    obtain ⟨i, hi⟩ := patch_cover g.S z
    let j := i.overOpen V
    have hz : (z : ℂ) ∈ j.U := ⟨hi, z.property⟩
    have hz' : (z : ℂ) ∈ lifts d j.image := j.mapsTo hz
    have e := sections_agree sp sq j hz (Nat.succ_pos k) ((hall k).base j z hz)
      (((hall k).fiber j z hz).mono (Nat.le_succ _)) (restrict (i.overOpen_le V) F)
      k (Nat.lt_succ_self _)
    rw [← coeff_readLocal_of_mem _ z.property, ← coeff_readLocal_of_mem _ z.property,
      ← hp.compatible _ _ (i.overOpen_le V) F z hz' k, ← hq.compatible _ _ (i.overOpen_le V) F z hz' k]
    exact e
  cases p
  cases q
  congr


end Rigidity

theorem harmonic_unique (hΩ : Normalized g Ω) (hp : IsHarmonic g Ω p)
    (hq : IsHarmonic g Ω q) : p = q :=
  Rigidity.unique hp hq (fun i ↦ pull_ext hp i i.baseRep i.fiberRep)
    (fun i ↦ pull_ext hq i i.baseRep i.fiberRep) hΩ

theorem harmonicRigidity : HarmonicRigidity := fun _ _ _ hΩ _ _ ↦ harmonic_unique hΩ

end EllipticNeighborhoods
