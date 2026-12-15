module

public import EllipticNeighborhoods.Geometry.VolumeUniqueness
public import EllipticNeighborhoods.Geometry.ChartPullback
public import EllipticNeighborhoods.Formal.Discrepancy

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter TopologicalSpace Series
open scoped Topology ContDiff Manifold

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {p q : Candidate g}
  {W : Opens d.E} {z : ℂ} {m : ℕ}


namespace Patch
variable {S : Surface d} (i : Patch S)

def baseSection : Formal S i.image :=
  (represents_existsUnique i (f := Prod.fst) (fun _ _ ↦ analyticAt_fst)).exists.choose

def fiberSection : Formal S i.image :=
  (represents_existsUnique i (f := Prod.snd) (fun _ _ ↦ analyticAt_snd)).exists.choose

def volumeSection (ρ : Volume S) : Formal S i.image :=
  (represents_existsUnique i (analyticOnNhd_rep (ρ i).val)).exists.choose

theorem baseRep : Represents i i.mapsTo Prod.fst i.baseSection :=
  (represents_existsUnique i (f := Prod.fst) (fun _ _ ↦ analyticAt_fst)).exists.choose_spec

theorem fiberRep : Represents i i.mapsTo Prod.snd i.fiberSection :=
  (represents_existsUnique i (f := Prod.snd) (fun _ _ ↦ analyticAt_snd)).exists.choose_spec

theorem volumeRep (ρ : Volume S) : Represents i i.mapsTo (rep (ρ i).val) (i.volumeSection ρ) :=
  (represents_existsUnique i (analyticOnNhd_rep (ρ i).val)).exists.choose_spec

def overOpen (W : Opens d.E) : Patch S where
  U := i.U ⊓ lifts d W
  e := i.e
  chart := i.chart
  src z hz := i.src z hz.1
  axis z hz := i.axis z hz.1

theorem overOpen_le (W : Opens d.E) : (i.overOpen W).image ≤ W := by
  rintro _ ⟨z, hz, rfl⟩
  exact hz.2

theorem overOpen_le_image (W : Opens d.E) : (i.overOpen W).image ≤ i.image := by
  rintro _ ⟨z, hz, rfl⟩
  exact i.mapsTo hz.1

end Patch

namespace Candidate

def read (p : Candidate g) (F : Formal g.S W) : Series := readLocal (p.φ W F)

def Z (p : Candidate g) (i : g.Chart) := p.read i.baseSection
def T (p : Candidate g) (i : g.Chart) := p.read i.fiberSection
def R (p : Candidate g) (i : g.Chart) : Series := PowerSeries.mk fun k ↦ coeff (k+1) (p.T i)
def unit (p : Candidate g) (Ω : Volume g.S) (i : g.Chart) := p.read (i.volumeSection Ω)

theorem coeff_R (p : Candidate g) (i : g.Chart) (k : ℕ) :
    coeff k (p.R i) = coeff (k+1) (p.T i) := coeff_mk _ _

end Candidate

namespace IsHarmonic

variable (hp : IsHarmonic g Ω p)
include hp

theorem kernel (F : Formal g.S W) : InKernel p.A (p.φ W F) := by
  change p.φ W F ∈ {f | InKernel p.A f}
  rw [← (hp.iso W).image]
  exact ⟨_, rfl⟩

theorem smooth (F : Formal g.S W) (k : ℕ) (hz : z ∈ lifts d W) :
    ContDiffAt ℝ ∞ (coeff k (p.read F)) z :=
  (((mem_range_readSection_iff _).mp (hp.kernel F).1).1 k).contDiffAt
    ((lifts d W).isOpen.mem_nhds hz)

theorem deck (F : Formal g.S W) (k : ℕ) (l : ℤ × ℤ) (hz : z ∈ lifts d W) :
    d.factor l z ^ k * coeff k (p.read F) (d.shift l z) = coeff k (p.read F) z := by
  let w : lifts d W := ⟨z, hz⟩
  unfold Candidate.read
  rw [coeff_readLocal_of_mem _ hz, coeff_readLocal_of_mem _ (shift_mem_lifts l w)]
  exact ((mem_range_readSection_iff _).mp (hp.kernel F).1).2 k l w

theorem constant {i : g.Chart} {f : Plane → ℂ} {F : Formal g.S i.image}
    (h : Represents i i.mapsTo f F) (hz : z ∈ i.U) : coeff 0 (p.read F) z = f (z, 0) := by
  exact coeff_zero_phi_represent hp h hz

theorem Z_zero (i : g.Chart) (hz : z ∈ i.U) : coeff 0 (p.Z i) z = z :=
  hp.constant i.baseRep hz

theorem T_zero (i : g.Chart) (hz : z ∈ i.U) : coeff 0 (p.T i) z = 0 :=
  hp.constant i.fiberRep hz

theorem unit_zero (hΩ : Normalized g Ω) (i : g.Chart) (hz : z ∈ i.U) :
    coeff 0 (p.unit Ω i) z = 1 :=
  (hp.constant (i.volumeRep Ω) hz).trans ((rep_eq_residue _ hz).trans (hΩ.2 i z hz))

theorem nabla_Z_zero (i : g.Chart) (hz : z ∈ i.U) : coeff 0 (nabla d (p.Z i)) z = 1 := by
  have he : coeff 0 (p.Z i) =ᶠ[𝓝 z] id :=
    (i.U.isOpen.eventually_mem hz).mono fun _ hw ↦ hp.Z_zero i hw
  rw [coeff_nabla, normalNabla, TauCeti.wirtingerDeriv_apply, he.fderiv_eq,
    ← TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_id]
  simp [TauCeti.thetaConnectionForm_def]

theorem chart (i : g.Chart) :
    (∀ z (hz : z ∈ i.U), coeff 1 (p.T i) z = TauCeti.holomorphicGerms.eval z hz (g.c i)) ∧
    PreservesForm d (readGlobal p.A) (p.Z i) (p.R i) (p.unit Ω i) i.U := by
  obtain ⟨U, h, hU, Z, T, u, hZ, hT, hu, e⟩ := hp.form i
  have ei : U = i.image := SetLike.coe_injective hU
  subst U
  rw [represents_unique rfl hZ i.baseRep, represents_unique rfl hT i.fiberRep,
      represents_unique rfl hu (i.volumeRep Ω)] at e
  exact e

end IsHarmonic

end EllipticNeighborhoods
