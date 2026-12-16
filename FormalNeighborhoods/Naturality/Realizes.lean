module

public import FormalNeighborhoods.Naturality.Marking.Transport

/-! A holomorphic map of covers realizes a linear map of the smooth
harmonic models. Its coordinate pullbacks determine it uniquely. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d d' : Data} {h : Walls d} {h' : Walls d'} {μ ν : ℝ} {m : ℕ}


open CategoryTheory
variable {s : HarmonicChart h μ} {t : HarmonicChart h' ν}
  {L K : formalPlane ⟶ formalPlane} {D E : Series → Series}

/-- The condition that a holomorphic map has the specified pullback when expressed in the two
harmonic charts. -/
def Realizes (s : HarmonicChart h μ) (t : HarmonicChart h' ν)
    (L : formalPlane ⟶ formalPlane) (D : Series → Series) : Prop :=
  ∃ Z V, HasCoordinates L Z V ∧ ∀ F, Entire F →
    pull s.Z s.T (pull Z V F) = D (pull t.Z t.T F)

theorem pull_normal (Z V : Series) (hv : coeff 0 V = 0) : pull Z V X = V := by
  ext i z
  exact pull_X_at (congrFun hv z) i

theorem Realizes.read (hL : Realizes s t L D) {Z V : Series} (eL : HasCoordinates L Z V) :
    pull s.Z s.T Z = D t.Z ∧ pull s.Z s.T V = D t.T := by
  obtain ⟨W,T,hK,e⟩ := hL
  obtain ⟨rfl,rfl⟩ := eL.injective hK
  exact ⟨by simpa only [pull_base_eq] using e _ Entire.base,
    by simpa only [pull_normal _ _ eL.regular.2.2,pull_normal _ _ t.normal_zero] using e _ Entire.X⟩

theorem Realizes.unique (hL : Realizes s t L D) (hK : Realizes s t K D) : L = K := by
  obtain ⟨Z,V,hl,_⟩ := id hL
  obtain ⟨W,T,hk,_⟩ := id hK
  have ez := s.pull_injective hl.regular.1 hk.regular.1
    ((hL.read hl).1.trans (hK.read hk).1.symm)
  have ev := s.pull_injective hl.regular.2.1 hk.regular.2.1
    ((hL.read hl).2.trans (hK.read hk).2.symm)
  subst W T
  exact hl.unique hk

theorem Realizes.linear {Z V : Series} {f r : ℂ → ℂ}
    (hl : HasCoordinates L Z V)
    (ez : pull s.Z s.T Z = linearPull f r t.Z)
    (ev : pull s.Z s.T V = linearPull f r t.T) :
    Realizes s t L (linearPull f r) := by
  obtain ⟨eZ,eV,hv⟩ := hl.regular
  refine ⟨Z,V,hl,fun F hF ↦ ?_⟩
  rw [pull_comp_entire eZ eV hF hv s.normal_zero,ez,ev,linearPull_pull]

theorem Realizes.identity (s : HarmonicChart h μ) : Realizes s s (𝟙 formalPlane) id := by
  refine ⟨Series.base,X,HasCoordinates.identity,fun F hF ↦ ?_⟩
  rw [pull_comp_entire Entire.base Entire.X hF coeff_zero_X s.normal_zero,
    pull_base_eq,pull_normal _ _ s.normal_zero]
  rfl

theorem Realizes.comp {d'' : Data} {h'' : Walls d''} {ρ : ℝ} {u : HarmonicChart h'' ρ}
    (hl : Realizes s t L D) (hk : Realizes t u K E) : Realizes s u (L ≫ K) (D ∘ E) := by
  obtain ⟨Z,V,eL,hL⟩ := hl
  obtain ⟨W,T,eK,hK⟩ := hk
  obtain ⟨ez,ev,hv⟩ := eL.regular
  obtain ⟨ew,et,ht⟩ := eK.regular
  refine ⟨_,_,eL.comp eK ez ev hv ew et ht,fun F hF ↦ ?_⟩
  have ep : Entire (pull W T F) := fun j z ↦ analytic_coeff_pull
    (fun i ↦ ew i z) (fun i ↦ et i z) (fun i ↦ hF i _) j
  rw [← pull_comp_entire ew et hF ht hv,hL _ ep,hK _ hF]
  rfl

theorem Realizes.exists_map (s : HarmonicChart h μ) (t : HarmonicChart h' ν)
    (A : Marking d d') (e : thetaPotential s.c = A.potential (thetaPotential t.c)) :
    ∃ L, Realizes s t L A.transport := by
  obtain ⟨Z,⟨ez,hz⟩,_⟩ := s.existsUnique_pull (A.smooth_transport t.smoothZ)
    (e.symm ▸ A.kernel_transport t.smoothZ t.kernelZ)
  obtain ⟨V,⟨ev,hv⟩,_⟩ := s.existsUnique_pull (A.smooth_transport t.smoothT)
    (e.symm ▸ A.kernel_transport t.smoothT t.kernelT)
  have h₀ : coeff 0 V = 0 := by
    funext z
    have eq := congrFun (congrArg (coeff 0) hv) z
    rw [coeff_zero_pull,s.base,A.coeff_transport,t.normal_zero,Pi.zero_apply,mul_zero] at eq
    exact eq
  exact ⟨_,Realizes.linear (Analytic.axisMorphism_hasCoordinates ez ev h₀) hz hv⟩

theorem Realizes.exists_iso (s : HarmonicChart h μ) (t : HarmonicChart h' ν)
    (A : Marking d d') (e : thetaPotential s.c = A.potential (thetaPotential t.c)) :
    ∃ L : formalPlane ≅ formalPlane, Realizes s t L.hom A.transport := by
  obtain ⟨L,hL⟩ := exists_map s t A e
  obtain ⟨K,hK⟩ := exists_map t s A.reverse (by rw [e,A.reverse_potential])
  have el := hL.comp hK
  have ek := hK.comp hL
  rw [show (A.transport ∘ A.reverse.transport : Series → Series) = id from funext A.transport_reverse] at el
  rw [show (A.reverse.transport ∘ A.transport : Series → Series) = id from funext A.reverse_transport] at ek
  exact ⟨⟨L,K,el.unique (identity s),ek.unique (identity t)⟩,hL⟩

theorem Realizes.leading {A : Marking d d'} (hl : Realizes s t L A.transport)
    {Z V : Series} (eL : HasCoordinates L Z V) :
    coeff 0 Z = A.point ∧ coeff 1 V = A.r := by
  obtain ⟨hz,hv⟩ := hl.read eL
  constructor
  · funext z
    have he := congrFun (congrArg (coeff 0) hz) z
    rwa [coeff_zero_pull,s.base,A.coeff_transport,pow_zero,one_mul,t.base] at he
  · funext z
    have he := congrFun (congrArg (coeff 1) hv) z
    rw [coeff_pull_of_vanish (congrFun s.normal_zero z) 1
      (fun j hj ↦ by rw [Nat.lt_one_iff.mp hj,eL.regular.2.2]),s.base,
      s.normal_one,A.coeff_transport,t.normal_one,Pi.one_apply,pow_one,pow_one,mul_one,Pi.one_apply,mul_one] at he
    exact he

end FormalNeighborhoods
