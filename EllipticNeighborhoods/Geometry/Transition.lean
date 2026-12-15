module

public import EllipticNeighborhoods.Geometry.Cousin
public import EllipticNeighborhoods.Formal.Discrepancy

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series
open scoped Topology ContDiff

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {S : Surface d}
  {m : ℕ} {z : ℂ}


variable {i j k : Patch S} {w u : ℂ}

structure Overlap (i j : Patch S) (z w : ℂ) : Prop where
  left : z ∈ i.U
  right : w ∈ j.U
  proj : d.proj w = d.proj z

def Patch.transZ (i j : Patch S) := jet (Prod.fst ∘ change i j)
def Patch.transT (i j : Patch S) := jet (Prod.snd ∘ change i j)
abbrev Patch.transfer (i j : Patch S) (F : Series) := alongTransition (change i j) F

namespace Overlap

theorem int (i j : Patch S) (a : ℤ) (hi : z ∈ i.U) (hj : z + a ∈ j.U) :
    Overlap i j z (z+a) :=
  ⟨hi, hj, by simpa [Data.shift] using d.proj_shift (a,0) z⟩

variable (h : Overlap i j z w)
include h

theorem symm : Overlap j i w z := ⟨h.right,h.left,h.proj.symm⟩

theorem trans (h' : Overlap j k w u) : Overlap i k z u :=
  ⟨h.left,h'.right,h'.proj.trans h.proj⟩

theorem axis : change i j (z,0) = (w,0) := by
  obtain ⟨l,rfl⟩ := d.exists_shift_of_proj_eq h.proj.symm
  exact change_axis i j l z h.left h.right

theorem analytic : AnalyticAt ℂ (change i j) (z,0) := by
  obtain ⟨l,rfl⟩ := d.exists_shift_of_proj_eq h.proj.symm
  exact change_analytic i j l z h.left h.right

theorem Z : i.transZ j ∈ coeffsAnalytic z := jet_analytic (analyticAt_fst.comp h.analytic)
theorem T : i.transT j ∈ coeffsAnalytic z := jet_analytic (analyticAt_snd.comp h.analytic)

theorem Z0 : coeff 0 (i.transZ j) z = w := by
  rw [Patch.transZ, coeff_jet_zero, Function.comp_apply, h.axis]

theorem T0 : coeff 0 (i.transT j) =ᶠ[𝓝 z] 0 := by
  obtain ⟨l, rfl⟩ := d.exists_shift_of_proj_eq h.proj.symm
  have hc : Continuous (d.shift l) := by unfold Data.shift; fun_prop
  filter_upwards [i.U.isOpen.mem_nhds h.left, hc.continuousAt.eventually
    (j.U.isOpen.eventually_mem h.right)] with t ht ht'
  rw [Patch.transT, coeff_jet_zero, Function.comp_apply, change_axis i j l t ht ht']
  rfl

theorem T1 : coeff 1 (i.transT j) z = jac (change i j) (z,0) := by
  obtain ⟨l,rfl⟩ := d.exists_shift_of_proj_eq h.proj.symm
  have ha := h.analytic
  have he := jet_vertical (analyticAt_snd.comp ha) 0
  rw [coeff_derivative, Pi.mul_apply, Nat.cast_zero, zero_add, zero_add, Pi.one_apply, mul_one,
    coeff_jet_zero] at he
  rw [Patch.transT, he, Function.comp_def, partialAt, ha.differentiableAt.hasFDerivAt.snd.fderiv,
    jac, change_deriv_axis i j l z h.left h.right]
  simp only [one_mul, zero_mul, sub_zero]
  rfl

theorem transfer {F : Series} (hf : F ∈ coeffsAnalytic w) :
    i.transfer j F ∈ coeffsAnalytic z :=
  analytic_coeff_pull (Z := i.transZ j) (V := i.transT j) h.Z h.T (by rw [h.Z0]; exact hf)

theorem pull_near {F G : Series} (he : Near w F G) :
    sameAt z (i.transfer j F) (i.transfer j G) :=
  evaluate_eq_iff.mp (Near.pull (Z := i.transZ j) (by rwa [h.Z0]) (i.transT j))

theorem leading {F G : Series} (hf : F ∈ coeffsAnalytic w) (hg : G ∈ coeffsAnalytic w)
    (he : ∀ a < m, coeff a F =ᶠ[𝓝 w] coeff a G) :
    coeff m (i.transfer j F) z - coeff m (i.transfer j G) z =
      (coeff m F w - coeff m G w) * jac (change i j) (z,0) ^ m := by
  let Z := i.transZ j
  let V := i.transT j
  have hz : coeff 0 Z z = w := h.Z0
  have hv : coeff 0 V z = 0 := h.T0.eq_of_nhds
  let a : coeffsAnalytic (coeff 0 Z z) := ⟨F, by rw [hz]; exact hf⟩
  let b : coeffsAnalytic (coeff 0 Z z) := ⟨G, by rw [hz]; exact hg⟩
  have eq : evaluate z (pull Z V (F - G)) =
      evaluate z (pull Z V F) - evaluate z (pull Z V G) :=
    map_sub (pullHom Z V z hv) a b
  have ha (a) (ha : a < m) : coeff a (F-G) =ᶠ[𝓝 (coeff 0 Z z)] 0 := by
    rw [hz, map_sub]
    filter_upwards [he a ha] with t ht
    rw [Pi.sub_apply, ht, sub_self]
    rfl
  have e := congrArg (coeff m) eq
  rw [map_sub, coeff_evaluate, coeff_evaluate, coeff_evaluate,
    coeff_pull_of_vanish hv _ ha, hz, map_sub, Pi.sub_apply, show coeff 1 V z = _ from h.T1] at e
  exact e.symm

theorem composition (h' : Overlap j k w u) {F : Series} (hf : F ∈ coeffsAnalytic u) :
    sameAt z (i.transfer j (j.transfer k F)) (i.transfer k F) := by
  have hc : Tendsto i.e.symm (𝓝 (z,0)) (𝓝 (S.ι (d.proj z))) := by
    rw [← i.axis z h.left]
    simpa only [i.e.left_inv (i.src z h.left)] using
      (i.e.symm.continuousAt (i.e.map_source (i.src z h.left))).tendsto
  have hj : S.ι (d.proj z) ∈ j.e.source := by rw [← h.proj]; exact j.src w h.right
  have he : change j k ∘ change i j =ᶠ[𝓝 (z,0)] change i k := by
    filter_upwards [hc.eventually (j.e.open_source.eventually_mem hj)] with p hp
    exact congrArg k.e (j.e.left_inv hp)
  have heq (r : Plane → ℂ) (hr : AnalyticAt ℂ r (u,0)) :
      evaluate z (i.transfer j (jet (r ∘ change j k))) = evaluate z (jet (r ∘ change i k)) := by
    rw [← evaluate_eq_iff.mpr (jet_comp_alongTransition (hr.comp_of_eq h'.analytic h'.axis)
      h.analytic h.axis)]
    exact evaluate_eq_iff.mpr (jet_congr (he.mono fun _ e ↦ congrArg r e))
  have a := pull_comp_at (Z' := i.transZ j) (V' := i.transT j)
    (Z := j.transZ k) (V := j.transT k) (F := F) (z := z)
    (by rw [h.Z0]; exact h'.Z) (by rw [h.Z0]; exact h'.T)
    (by rw [h.Z0]; exact h'.T0) h.T0.eq_of_nhds (by rw [h.Z0, h'.Z0]; exact hf)
  have hz : sameAt z (i.transfer j (j.transZ k)) (i.transZ k) :=
    evaluate_eq_iff.mp (heq Prod.fst analyticAt_fst)
  have ht : sameAt z (i.transfer j (j.transT k)) (i.transT k) :=
    evaluate_eq_iff.mp (heq Prod.snd analyticAt_snd)
  intro n
  exact (a n).trans (AgreeBelow.pull (m := n+1) (Nat.succ_pos n)
    (fun r _ ↦ hz r) (fun r _ ↦ ht r) F n (Nat.lt_succ_self _))

end Overlap

theorem conormal_ne (g : BoundaryGerm d) (i : g.Chart) {z : ℂ} (hz : z ∈ i.U) :
    conormal g i z ≠ 0 := by
  rw [conormal_eq g i hz]
  exact conormal_ne_zero g i hz

theorem change_jac_int (g : BoundaryGerm d) (i j : g.Chart) (a : ℤ)
    (hi : z ∈ i.U) (hj : z + a ∈ j.U) :
    jac (change i j) (z,0) * conormal g i z = conormal g j (z+a) := by
  simpa [Data.shift, Data.factor, TauCeti.thetaFactor_def] using
    change_jac_factor g i j (a,0) z hi (by simpa [Data.shift] using hj)

theorem Overlap.leading_shift (h : Overlap i j z w) (hm : 0 < m)
    {F G : Series} (hf : F ∈ coeffsAnalytic w) (hg : G ∈ coeffsAnalytic w)
    (a : ℂ) (he : ∀ k < m, coeff k F =ᶠ[𝓝 w] coeff k (G + C (fun _ : ℂ ↦ a))) :
    coeff m (i.transfer j F) z - coeff m (i.transfer j G) z =
      (coeff m F w - coeff m G w) * jac (change i j) (z,0) ^ m := by
  have ha : C (fun _ : ℂ ↦ a) ∈ coeffsAnalytic w := (constant _ analyticAt_const).property
  have hg' := (coeffsAnalytic w).add_mem hg ha
  have e := h.leading hf hg' he
  have hv : coeff m (i.transfer j (G + C (fun _ : ℂ ↦ a))) z =
      coeff m (i.transfer j G + C (fun _ : ℂ ↦ a)) z := by
    have e' := pull_add_at (Z := i.transZ j) (V := i.transT j) (z := z)
      (F := G) (G := C (fun _ : ℂ ↦ a)) (by rw [h.Z0]; exact hg) (by rw [h.Z0]; exact ha) m
    rw [pull_scalar] at e'
    exact e'
  rw [hv, map_add, map_add, coeff_C, ite_eq_right hm.ne', add_zero, add_zero] at e
  exact e

theorem Overlap.transfer_below (h : Overlap i j z w) {F G : Series}
    (he : ∀ l < m, coeff l F =ᶠ[𝓝 w] coeff l G) :
    AgreeBelow z m (i.transfer j F) (i.transfer j G) := by
  intro l hl
  exact coeff_pull_congr (Z := i.transZ j) (V := i.transT j) (by
    rw [h.Z0]
    exact fun k hk ↦ he k (hk.trans_lt hl))

end EllipticNeighborhoods
