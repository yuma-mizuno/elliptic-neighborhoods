module

public import FormalNeighborhoods.Analytic.Weighted.Kernel
public import FormalNeighborhoods.Theta.LiftableWalls

/-!
# Realization of weighted equations by walls

Weighted equations with the prescribed theta specialization present the pole Rees algebra of a
wall neighborhood. The resulting wall data admit lifts of all theta sections at the chosen cut.
-/

public section
noncomputable section

namespace FormalNeighborhoods
open PowerSeries MvPolynomial

variable {d : Data} {r k : ℕ}

/-- Every homogeneous deformation of a theta cone gives a liftable wall sequence
whose pole filtration has the prescribed presentation. -/
theorem ThetaCone.exists_poleReesPresentation (D : ThetaCone d r k) (μ : ℝ)
    (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ)
    (hg : ∀ j, (G j).IsWeightedHomogeneous (coneWeights D.w) (D.e j))
    (hg₀ : ∀ j, specializeNormal r (G j) = D.R j) :
    ∃ h : Walls d, LiftsAll h μ ∧ Nonempty (PoleReesPresentation h μ D.w D.x G) := by
  obtain ⟨L,hL,hLG⟩ := D.exists_equationLifts G hg₀
  have hl (i : Fin r) := (hL i).1
  have eL (i : Fin r) := (hL i).2.1
  have pL (i : Fin r) := (hL i).2.2
  obtain ⟨T,hT,hT₀,hCov⟩ := D.exists_equationDeck eL pL hl hg hg₀ hLG
  obtain ⟨U,hU,hU₀⟩ := D.exists_equationVolume eL pL hl hg hg₀ hLG hT.1 hT.2.1 hT₀.1
    (fun z ↦ hT₀.2 ▸ d.factor_nonzero (0,1) z) hCov
  have hc : Differentiable ℂ (1 : ℂ → ℂ) ∧ Function.Periodic (1 : ℂ → ℂ) 1 ∧
      (∀ z, (1 : ℂ → ℂ) z ≠ 0) ∧
      ∀ z, coeff 0 T.R z * (1 : ℂ → ℂ) (z+d.τ) = d.factor (0,1) z * (1 : ℂ → ℂ) z := by
    exact ⟨differentiable_const 1,fun z ↦ rfl,fun _ ↦ one_ne_zero,fun z ↦ by rw [hT₀.2]; rfl⟩
  obtain ⟨h,B,hB⟩ := ChartMap.normalizes_at_cut hT hT₀.1 hc hU hU₀ μ
  obtain ⟨Y,hY,hGY⟩ := hB.transport_weighted D eL pL hl hCov hg hLG
  have hi := D.image_eq_of_poleNumerators hY
  refine ⟨h,?_,⟨⟨Y,hY,hi,D.kernel_eq_of_equations (fun i ↦ (hY i).1) hg hg₀ hGY⟩⟩⟩
  intro m f
  obtain ⟨p,hp,he⟩ := (D.presentation.2 m).ge f.property
  let q : MvPolynomial (Unit ⊕ Fin r) ℂ := rename Sum.inr p
  have hq : q.IsWeightedHomogeneous (coneWeights D.w) m := rename_weighted Sum.inr_injective hp
  have he' : coeff 0 (poleNumeratorEval Y q) = f.val := by
    change coeff 0 (aeval (Sum.elim (fun _ ↦ PowerSeries.X) Y) (rename Sum.inr p)) = _
    rw [aeval_rename,coeff_zero_polyEval]
    have hh : (fun i ↦ coeff 0 ((Sum.elim (fun _ : Unit ↦ PowerSeries.X) Y ∘ Sum.inr) i)) = D.x :=
      funext fun i ↦ (hY i).1
    rw [hh]
    exact he
  exact ⟨poleNumeratorEval Y q,(hi m).le ⟨q,hq,rfl⟩,he'⟩

end FormalNeighborhoods
