module

public import FormalNeighborhoods.Theta.Bracket.Basic
public import FormalNeighborhoods.Naturality.Marking.Basic

/-!
# Pullback of theta sections and coordinates

A marking pulls back a section by its affine base map and inverse normal multiplier. The same operation on Gaussian-normalized coordinates is characterized by its action on each theta level.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

variable {d d' : Data}

private def pullbackLinear (A : Marking d d') (m : ℕ) :
    ThetaPiece d' m →ₗ[ℂ] ThetaPiece d m where
  toFun f := ⟨fun z ↦ (A.r z)⁻¹ ^ m * f.val (A.point z), by
    have hf := thetaPiece_mem_iff.mp f.property
    refine thetaPiece_mem_iff.mpr ⟨?_, fun l z ↦ ?_⟩
    · exact ((A.regular.inv A.unit).pow m).mul
        (hf.1.comp (by unfold Marking.point; fun_prop))
    · have hbase := A.base l z
      change A.point (d.shift l z) = d'.shift (A.L l) (A.point z) at hbase
      rw [hbase, hf.2, ← mul_assoc, ← mul_pow, A.marking_factor, mul_pow, mul_assoc]⟩
  map_add' f g := by
    apply Subtype.ext
    funext z
    exact mul_add _ _ _
  map_smul' c f := by
    apply Subtype.ext
    funext z
    exact mul_left_comm _ _ _

private def sectionPullback (A : Marking d d') (m : ℕ) :
    ThetaPiece d' m ≃ₗ[ℂ] ThetaPiece d m where
  __ := pullbackLinear A m
  invFun := pullbackLinear A.reverse m
  left_inv f := by
    apply Subtype.ext
    funext w
    change ((A.r (A.unpoint w))⁻¹)⁻¹ ^ m *
      ((A.r (A.unpoint w))⁻¹ ^ m * f.val (A.point (A.unpoint w))) = f.val w
    rw [A.mark_unpoint, inv_inv, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (A.unit _),
      one_pow, one_mul]
  right_inv f := by
    apply Subtype.ext
    funext z
    change (A.r z)⁻¹ ^ m * (((A.r (A.unpoint (A.point z)))⁻¹)⁻¹ ^ m *
      f.val (A.unpoint (A.point z))) = f.val z
    rw [A.unmark_point, inv_inv, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (A.unit _),
      one_pow, one_mul]

/-- Convert Gaussian-normalized coordinates at a positive level into the section. -/
def normalizedBasis (d : Data) (m : ℕ) (hm : 0 < m) :
    (Fin (d.n * m) → ℂ) ≃ₗ[ℂ] ThetaPiece d m :=
  (LinearEquiv.piCongrRight fun j : Fin (d.n * m) ↦
    LinearEquiv.smulOfNeZero ℂ ℂ (Complex.exp (kappa * d.τ * (j.val : ℂ)^2 / (2 * d.n * m)))
      (Complex.exp_ne_zero _)).trans
      (TauCeti.thetaSectionsBasis (Nat.mul_pos d.hn hm) d.hτ 0 0).equivFun.symm

/-- Gaussian-normalized coefficients reconstruct the theta section by expansion in the normalized
theta basis. -/
theorem normalizedBasis_apply (d : Data) (m : ℕ) (hm : 0 < m)
    (v : Fin (d.n * m) → ℂ) :
    normalizedBasis d m hm v = ∑ j, v j • sigma d m j := by
  rw [normalizedBasis, LinearEquiv.trans_apply, Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sigma, ← mul_smul]
  congr 1
  exact mul_comm _ _

@[simp] theorem thetaLevel_zero (d : Data) {M : ℕ}
    (x : ThetaVector d.n M) (h : 0 ≤ M) (z : ℂ) :
    (thetaLevel d x 0 h).val z = x.1 := by
  simp [thetaLevel]

theorem thetaLevel_positive (d : Data) {M m : ℕ} (hm : m ≤ M) (hp : 0 < m)
    (x : ThetaVector d.n M) :
    thetaLevel d x m hm =
      normalizedBasis d m hp (fun j ↦ x.2 ⟨⟨m, Nat.lt_succ_of_le hm⟩, j⟩) := by
  rw [thetaLevel, dite_eq_right hp.ne', normalizedBasis_apply]

theorem thetaIndex_positive {n M : ℕ} (i : ThetaIndex n M) : 0 < i.1.val :=
  Nat.pos_of_ne_zero fun hi ↦ by simpa [hi] using i.2.isLt

/-- The theta sections in each level determine the whole coordinate vector. -/
theorem ThetaVector.ext_levels {M : ℕ} {x y : ThetaVector d.n M}
    (h : ∀ m (hm : m ≤ M), thetaLevel d x m hm = thetaLevel d y m hm) : x = y := by
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · simpa only [thetaLevel_zero] using congrArg (fun f : ThetaPiece d 0 ↦ f.val 0) (h 0 (Nat.zero_le M))
  · have hp := thetaIndex_positive i
    have hm := Nat.le_of_lt_succ i.1.isLt
    have he := h i.1.val hm
    rw [thetaLevel_positive d hm hp, thetaLevel_positive d hm hp] at he
    exact congrFun ((normalizedBasis d i.1.val hp).injective he) i.2

private def positivePullback (A : Marking d d') (m : ℕ) (hm : 0 < m) :
    (Fin (d'.n * m) → ℂ) ≃ₗ[ℂ] (Fin (d.n * m) → ℂ) :=
  (normalizedBasis d' m hm).trans ((sectionPullback A m).trans (normalizedBasis d m hm).symm)

private def vectorPullback (A : Marking d d') (M : ℕ) :
    ThetaVector d'.n M ≃ₗ[ℂ] ThetaVector d.n M where
  toFun x := ⟨x.1, fun i ↦
    positivePullback A i.1.val (thetaIndex_positive i) (fun j ↦ x.2 ⟨i.1, j⟩) i.2⟩
  invFun x := ⟨x.1, fun i ↦
    (positivePullback A i.1.val (thetaIndex_positive i)).symm (fun j ↦ x.2 ⟨i.1, j⟩) i.2⟩
  left_inv x := by
    refine Prod.ext rfl (funext fun i ↦ ?_)
    exact congrFun ((positivePullback A i.1.val (thetaIndex_positive i)).symm_apply_apply
      (fun j ↦ x.2 ⟨i.1, j⟩)) i.2
  right_inv x := by
    refine Prod.ext rfl (funext fun i ↦ ?_)
    exact congrFun ((positivePullback A i.1.val (thetaIndex_positive i)).apply_symm_apply
      (fun j ↦ x.2 ⟨i.1, j⟩)) i.2
  map_add' x y := by
    refine Prod.ext rfl (funext fun i ↦ ?_)
    exact congrFun ((positivePullback A i.1.val (thetaIndex_positive i)).map_add
      (fun j ↦ x.2 ⟨i.1, j⟩) (fun j ↦ y.2 ⟨i.1, j⟩)) i.2
  map_smul' c x := by
    refine Prod.ext rfl (funext fun i ↦ ?_)
    exact congrFun ((positivePullback A i.1.val (thetaIndex_positive i)).map_smul c
      (fun j ↦ x.2 ⟨i.1, j⟩)) i.2

private def canonicalPullback (A : Marking d d') : ThetaPullback A where
  T := sectionPullback A
  eval := fun _ _ _ ↦ rfl
  B := vectorPullback A
  scalar := fun _ _ ↦ rfl
  levels := fun M x m hm ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · apply Subtype.ext
      funext z
      simp [thetaLevel, sectionPullback, pullbackLinear, vectorPullback]
    · rw [thetaLevel_positive d hm hp, thetaLevel_positive d' hm hp]
      change normalizedBasis d m hp
          (positivePullback A m hp (fun j ↦ x.2 ⟨⟨m, Nat.lt_succ_of_le hm⟩, j⟩)) =
        sectionPullback A m
          (normalizedBasis d' m hp (fun j ↦ x.2 ⟨⟨m, Nat.lt_succ_of_le hm⟩, j⟩))
      simp [positivePullback]

/-- A marking determines a unique pullback on theta sections and on their level coordinates. -/
theorem existsUnique_thetaPullback {d' : Data} (A : Marking d d') :
    Nonempty (Unique (ThetaPullback A)) := by
  refine ⟨⟨⟨canonicalPullback A⟩, fun R ↦ ?_⟩⟩
  let S := canonicalPullback A
  change R = S
  have hT : R.T = S.T := by
    funext m
    apply LinearEquiv.ext
    intro f
    apply Subtype.ext
    exact funext fun z ↦ (R.eval m f z).trans (S.eval m f z).symm
  have hB : R.B = S.B := by
    funext M
    apply LinearEquiv.ext
    intro x
    apply ThetaVector.ext_levels (d := d)
    intro m hm
    rw [R.levels, S.levels, hT]
  rcases R with ⟨T, he, B, hs, hl⟩
  rcases S with ⟨T', he', B', hs', hl'⟩
  dsimp only at hT hB
  cases hT
  cases hB
  rfl

end FormalNeighborhoods
