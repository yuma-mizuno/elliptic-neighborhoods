module

public import EllipticNeighborhoods.Walls.StepForm
public import EllipticNeighborhoods.Walls.StandardLeading
public import EllipticNeighborhoods.Geometry.CoverComparison
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series
open scoped Topology ContDiff

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {S : Surface d}
  {m : ℕ} {z : ℂ}


variable {B : g.Chart → ChartMap} {i j : g.Chart} {w : ℂ}

namespace Normalization

variable {h : Walls d} {ss : List ℚ} {a : ℤ}


def target (B : g.Chart → ChartMap) (h : Walls d) (ss : List ℚ) (i : g.Chart) :=
  (B i).act (standardStep h ss base)

def DeckBelow (B : g.Chart → ChartMap) (h : Walls d) (ss : List ℚ) (m : ℕ) :=
  ∀ (i j : g.Chart) (a : ℤ) z, z ∈ i.U → d.shift (a,1) z ∈ j.U →
    AgreeBelow z m (i.transfer j (B j).Z) (target B h ss i + C (fun _ : ℂ ↦ (a : ℂ)))

abbrev PeriodicBelow (B : g.Chart → ChartMap) (m : ℕ) :=
  BaseLift g.S (fun i ↦ (B i).Z) m

def error (B : g.Chart → ChartMap) (h : Walls d) (ss : List ℚ) (m : ℕ)
    (i j : g.Chart) (z : ℂ) : ℂ :=
  (coeff m (i.transfer j (B j).Z) z - coeff m (target B h ss i) z) * conormal g i z ^ m

theorem pull_int (Z V F : Series) (d : Data) (a : ℤ) :
    pull (Z + C (fun _ : ℂ ↦ (a : ℂ))) V F = pull Z V (deckPull d (a,0) F) := by
  have he (k : ℕ) : coeff k (deckPull d (a,0) F) = fun w ↦ coeff k F (w+a) :=
    funext (coeff_deckPull_int d a F k)
  ext k x
  simp only [pull, coeff_mk, he, iteratedDeriv_comp_add_const, map_add, coeff_zero_C,
    Pi.add_apply, add_sub_add_right_eq_sub]

theorem pull_scalar_add (Z V F : Series) (hF : Entire F) (a : ℂ) :
    pull Z V (F + C (fun _ ↦ a)) = pull Z V F + C (fun _ ↦ a) := by
  ext k x
  have hc : C (fun _ : ℂ ↦ a) ∈ coeffsAnalytic (coeff 0 Z x) :=
    (constant _ analyticAt_const).property
  rw [pull_add_at (fun j ↦ hF j _) hc, pull_scalar]

variable (hΩ : Normalized g Ω) (b : Adapted g Ω B)
include b

theorem target_analytic (i : g.Chart) (hi : z ∈ i.U) (h : Walls d) (ss : List ℚ) :
    target B h ss i ∈ coeffsAnalytic z :=
  analytic_coeff_pull (b.analytic_Z i hi) (b.analytic_T i hi)
    (fun k ↦ entire_standardStep h ss entire_base k _)

theorem target0 (i : g.Chart) (hi : z ∈ i.U) (h : Walls d) (ss : List ℚ) :
    coeff 0 (target B h ss i) z = z + d.τ := by
  rw [target, ChartMap.act, coeff_zero_pull, b.Z0 i hi, coeff_zero_standardStep, base]
  simp

theorem initial (h : Walls d) (ss : List ℚ) : DeckBelow B h ss 1 := by
  intro i j a w hi hj k hk
  obtain rfl : k = 0 := by omega
  have e : Overlap i j w (d.shift (a,1) w) := ⟨hi,hj,d.proj_shift _ _⟩
  change coeff 0 (pull (i.transZ j) (i.transT j) (B j).Z) w = _
  rw [coeff_zero_pull, e.Z0, b.Z0 j hj, map_add, Pi.add_apply, target0 b i hi, coeff_zero_C]
  simp [Data.shift, add_right_comm w]

include hΩ in
theorem target_periodic (p : PeriodicBelow B m) (hm : 0 < m)
    (h : Walls d) (ss : List ℚ) (i j : g.Chart) (a : ℤ) (hi : z ∈ i.U) (hj : z + a ∈ j.U) :
    AgreeBelow z m (i.transfer j (target B h ss j))
      (target B h ss i + C (fun _ : ℂ ↦ (a : ℂ))) := by
  have e := Overlap.int i j a hi hj
  have hcomp := pull_comp_at (Z' := i.transZ j) (V' := i.transT j) (z := z)
    (Z := (B j).Z) (V := X * (B j).R) (F := standardStep h ss base)
    (by rw [e.Z0]; exact b.analytic_Z j hj) (by rw [e.Z0]; exact b.analytic_T j hj)
    (by simp) e.T0.eq_of_nhds (fun k ↦ entire_standardStep h ss entire_base k _)
  have he := AgreeBelow.pull hm (p.glue i j a z hi hj)
    ((BaseLift.normal_glue hΩ b p i j a hi hj).mono (Nat.le_succ m)) (standardStep h ss base)
  rw [pull_int _ _ _ d, standardStep_base_translate, pull_scalar_add _ _ _
    (entire_standardStep _ _ entire_base)] at he
  exact fun k hk ↦ (hcomp k).trans (he k hk)


theorem error_right (p : PeriodicBelow B (m+1)) (hm : 0 < m)
    (h : Walls d) (ss : List ℚ) (i j k : g.Chart) (a c : ℤ)
    (hi : z ∈ i.U) (hj : d.shift (a,1) z ∈ j.U) (hk : d.shift (c,1) z ∈ k.U) :
    error B h ss m i j z = error B h ss m i k z := by
  have e : Overlap i j z (d.shift (a,1) z) := ⟨hi,hj,d.proj_shift _ _⟩
  have hs : d.shift (a,1) z + ((c - a : ℤ) : ℂ) = d.shift (c,1) z := by
    simp [Data.shift]; ring
  have hk' : d.shift (a,1) z + ((c-a : ℤ) : ℂ) ∈ k.U := hs.symm ▸ hk
  have e' := Overlap.int j k (c-a) hj hk'
  have ha := b.analytic_Z k hk'
  have ht := e.leading_shift hm (e'.transfer ha) (b.analytic_Z j hj) (c-a : ℤ)
    (fun r hr ↦ p.near j k (c-a) hj hk' r (hr.trans (Nat.lt_succ_self _)))
  have he := p.glue j k (c-a) _ hj hk' m (Nat.lt_succ_self _)
  rw [map_add, coeff_C, ite_eq_right hm.ne', add_zero] at he
  rw [e.composition e' ha m, he, sub_self, zero_mul, sub_eq_zero] at ht
  rw [error, error, ht]

include hΩ in
theorem error_left (p : PeriodicBelow B (m+1)) (hm : 0 < m) (hd : DeckBelow B h ss m)
    (i j k : g.Chart) (a c : ℤ) (hi : z ∈ i.U) (hj : z + a ∈ j.U)
    (hk : d.shift (c,1) (z+a) ∈ k.U) :
    error B h ss m i k z = error B h ss m j k (z+a) := by
  have e := Overlap.int i j a hi hj
  have e' : Overlap j k (z+a) (d.shift (c,1) (z+a)) := ⟨hj,hk,d.proj_shift _ _⟩
  have ha := b.analytic_Z k hk
  have ht := e.leading_shift hm (e'.transfer ha) (target_analytic b j hj h ss) c (by
    intro l hl
    have hc : Continuous (d.shift (c,1)) := by unfold Data.shift; fun_prop
    filter_upwards [j.U.isOpen.mem_nhds hj, hc.continuousAt.eventually (k.U.isOpen.eventually_mem hk)]
      with w hw hw' using hd j k c w hw hw' l hl)
  have he := target_periodic hΩ b p (Nat.succ_pos m) h ss i j a hi hj m (Nat.lt_succ_self _)
  rw [map_add, coeff_C, ite_eq_right hm.ne', add_zero] at he
  rw [e.composition e' ha m, he] at ht
  rw [error, error, ht, ← change_jac_int g i j a hi hj, mul_pow, mul_assoc]

include hΩ in
theorem periodic_error (p : PeriodicBelow B (m+1)) (hm : 0 < m) (hd : DeckBelow B h ss m) :
    ∃ R : ℂ → ℂ, Differentiable ℂ R ∧ Function.Periodic R 1 ∧
      ∀ (i j : g.Chart) (a : ℤ) z, z ∈ i.U → d.shift (a,1) z ∈ j.U →
        R z = error B h ss m i j z := by
  choose I hI using patch_cover g.S
  let J := fun w ↦ I (d.shift (0,1) w)
  let R := fun w ↦ error B h ss m (I w) (J w) w
  have he (i j : g.Chart) (a : ℤ) (w : ℂ) (hi : w ∈ i.U) (hj : d.shift (a,1) w ∈ j.U) :
      R w = error B h ss m i j w := by
    refine (error_right b p hm h ss (I w) (J w) j 0 a (hI w) (hI _) hj).trans ?_
    simpa using error_left hΩ b p hm hd (I w) i j 0 a (hI w) (by simpa) (by simpa using hj)
  refine ⟨R, ?_, ?_, he⟩
  · intro w
    have e : Overlap (I w) (J w) w (d.shift (0,1) w) := ⟨hI _,hI _,d.proj_shift _ _⟩
    have ha := e.transfer (b.analytic_Z _ e.right)
    have hc : Continuous (d.shift (0,1)) := by unfold Data.shift; fun_prop
    have hR : AnalyticAt ℂ (error B h ss m (I w) (J w)) w :=
      ((ha m).sub (target_analytic b _ e.left h ss m)).mul
        ((conormal_analytic g _ w e.left).pow m)
    apply hR.differentiableAt.congr_of_eventuallyEq
    filter_upwards [(I w).U.isOpen.mem_nhds e.left, hc.continuousAt.eventually
      ((J w).U.isOpen.eventually_mem e.right)] with t ht ht' using he _ _ 0 _ ht ht'
  · intro w
    have hh : d.shift (0,1) (w+1) = d.shift (1,1) w := by simp [Data.shift]
    have hj : d.shift (1,1) w ∈ (J (w+1)).U := hh ▸ hI _
    rw [he (I w) (J (w+1)) 1 w (hI w) hj]
    simpa [R] using (error_left hΩ b p hm hd (I w) (I (w+1)) (J (w+1)) 1 0 (hI w)
      (by simpa using hI (w+1)) (by simpa using hI (d.shift (0,1) (w+1)))).symm

end Normalization
end EllipticNeighborhoods
