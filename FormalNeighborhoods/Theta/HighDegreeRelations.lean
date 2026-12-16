module

public import FormalNeighborhoods.Theta.Jacobian.Dimension
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.Analysis.Complex.Theta.Vanishing

/-!
# Theta rings generated in degree one

The degree-one evaluation map presents theta sections as polynomials in a basis of sections when the degree is sufficiently large.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods
open MvPolynomial EllipticPoleBasis
open scoped PeriodPair

private theorem pole_order_split {n m s : ℕ} (hn : 3 ≤ n) (hm : 0 < m)
    (hs : s ≤ n*(m+1)) (h₁ : s ≠ 1) :
    ∃ (a b : ℕ), a ≤ n ∧ b ≤ n*m ∧ a ≠ 1 ∧ b ≠ 1 ∧ a+b = s := by
  have hm' : 1 ≤ m := hm
  have hnm : 3 ≤ n*m := by nlinarith
  rw [Nat.mul_succ] at hs
  by_cases h : s ≤ n
  · exact ⟨s,0,h,by omega,h₁,by decide,by omega⟩
  by_cases h' : s ≤ n*m
  · exact ⟨0,s,by omega,h',by decide,h₁,by omega⟩
  by_cases hs' : s - n*m = 1
  · exact ⟨2,n*m-1,by omega,by omega,by decide,by omega,by omega⟩
  · exact ⟨s-n*m,n*m,by omega,le_rfl,hs',by omega,by omega⟩

/-- The degree-one generators viewed as sections of the positive-degree normal bundle. -/
abbrev degreeOneSections (d : Data) (i : Fin d.n) : ThetaPiece d 1 :=
  thetaBasisByOrder d 1 (by decide) (Fin.cast (Nat.mul_one d.n).symm i)

/-- Evaluate polynomials at the theta sections in the Weierstrass basis of degree one. -/
def degreeOneEval (d : Data) : MvPolynomial (Fin d.n) ℂ →ₐ[ℂ] (ℂ → ℂ) :=
  aeval fun i ↦ (degreeOneSections d i).val

theorem degreeOneEval_X (d : Data) (i : Fin d.n) :
    degreeOneEval d (X i) = (degreeOneSections d i).val := by simp [degreeOneEval]

/-- For degree at least three, every theta section is the evaluation of a homogeneous polynomial
in the degree-one theta basis. -/
theorem theta_degree_one_generates (d : Data) (hn : 3 ≤ d.n) (m : ℕ)
    (f : ThetaPiece d m) :
    ∃ P : MvPolynomial (Fin d.n) ℂ, P.IsHomogeneous m ∧ degreeOneEval d P = f.val := by
  classical
  have eC (c : ℂ) (p : MvPolynomial (Fin d.n) ℂ) :
      degreeOneEval d (C c * p) = c • degreeOneEval d p := by rw [C_mul', map_smul]
  induction m with
  | zero =>
    have hf : f.val ∈ TauCeti.thetaSections 0 d.τ 0 0 := by
      simpa only [ThetaPiece,Nat.mul_zero] using f.property
    obtain ⟨c,hc⟩ := (TauCeti.mem_thetaSections_zero_iff_const d.hτ.ne'
      ⟨0, by simp⟩ ⟨0,by simp⟩).mp hf
    refine ⟨C c,isHomogeneous_C (Fin d.n) _, ?_⟩
    rw [hc,degreeOneEval,aeval_C]
    rfl
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      let B : Module.Basis (Fin d.n) ℂ (ThetaPiece d 1) :=
        (thetaBasisByOrder d 1 (by decide)).reindex (finCongr (Nat.mul_one d.n))
      refine ⟨∑ i, C (B.repr f i) * X i, ?_, ?_⟩
      · change _ ∈ homogeneousSubmodule (Fin d.n) ℂ 1
        exact Submodule.sum_mem _ (fun i _ ↦ (isHomogeneous_C (Fin d.n) (B.repr f i)).mul (isHomogeneous_X ℂ i))
      · have he := congrArg Subtype.val (B.sum_repr f)
        simp only [Submodule.coe_sum, Submodule.coe_smul, Module.Basis.reindex_apply, B,
          finCongr_symm, finCongr_apply] at he
        simpa only [map_sum, eC,degreeOneEval_X,B,degreeOneSections] using he
    · have hpos : 0 < m := Nat.pos_of_ne_zero hm
      let R : Fin (d.n*(m+1)) → ℕ := poleIndex
      let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
      have ex (i : Fin (d.n*(m+1))) :
          ∃ (F : ThetaPiece d 1) (G : ThetaPiece d m),
            meromorphicOrderAt (F.val * G.val) (pole τ) = ↑(((d.n*(m+1) : ℕ) : ℤ) - R i) := by
        obtain ⟨a,b,ha,hb,ha₁,hb₁,hab⟩ := pole_order_split hn hpos (poleIndex_le i) (poleIndex_ne_one i)
        obtain ⟨F,hF⟩ := exists_monomialSection_of_pole_order τ d.n a ha ha₁
        obtain ⟨G,hG⟩ := exists_monomialSection_of_pole_order τ (d.n*m) b hb hb₁
        let F' : ThetaPiece d 1 := ⟨F.val,by simpa only [ThetaPiece,Nat.mul_one] using F.property⟩
        refine ⟨F',G,?_⟩
        change meromorphicOrderAt (F.val * G.val) (pole τ) = _
        rw [meromorphicOrderAt_mul ((TauCeti.mem_thetaSections_iff.mp F.property).1.analyticAt _).meromorphicAt
          ((TauCeti.mem_thetaSections_iff.mp G.property).1.analyticAt _).meromorphicAt, hF,hG,
          ← WithTop.coe_add, WithTop.coe_inj]
        change a+b = R i at hab
        rw [← hab,Nat.mul_succ]
        push_cast
        ring
      choose F G hFG using ex
      let W (i : Fin (d.n*(m+1))) : ThetaPiece d (m+1) :=
        ⟨(F i).val * (G i).val, by
          have he : (F i).val * (G i).val ∈ ThetaPiece d (1+m) := (multiplyTheta (G i) (F i)).property
          simpa only [add_comm 1 m] using he⟩
      have hOrder (i : Fin (d.n*(m+1))) :
          meromorphicOrderAt (W i).val (pole τ) = ↑(((d.n*(m+1) : ℕ) : ℤ) - R i) := hFG i
      have hLi : LinearIndependent ℂ W := by
        apply theta_linearIndependent_of_order W (pole τ)
        · intro i
          rw [hOrder]
          exact WithTop.coe_ne_top
        · intro i j h
          change meromorphicOrderAt (W i).val (pole τ) = meromorphicOrderAt (W j).val (pole τ) at h
          rw [hOrder,hOrder,WithTop.coe_inj] at h
          apply poleIndex_injective
          change R i = R j
          have he : (R i : ℤ) = R j := by omega
          exact_mod_cast he
      let B := basisOfLinearIndependentOfCardEqFinrank' W hLi (by
        rw [thetaPiece_finrank,Fintype.card_fin,ite_eq_right (Nat.succ_ne_zero _)])
      have exF (i : Fin (d.n*(m+1))) : ∃ p : MvPolynomial (Fin d.n) ℂ, p.IsHomogeneous 1 ∧
          degreeOneEval d p = (F i).val := by
        let B₁ : Module.Basis (Fin d.n) ℂ (ThetaPiece d 1) :=
          (thetaBasisByOrder d 1 (by decide)).reindex (finCongr (Nat.mul_one d.n))
        refine ⟨∑ j, C (B₁.repr (F i) j) * X j, ?_, ?_⟩
        · change _ ∈ homogeneousSubmodule (Fin d.n) ℂ 1
          exact Submodule.sum_mem _ (fun j _ ↦ (isHomogeneous_C (Fin d.n) _).mul (isHomogeneous_X ℂ j))
        · have he := congrArg Subtype.val (B₁.sum_repr (F i))
          simp only [Submodule.coe_sum,Submodule.coe_smul,Module.Basis.reindex_apply,B₁,
            finCongr_symm,finCongr_apply] at he
          simpa only [map_sum,eC,degreeOneEval_X,B₁,degreeOneSections] using he
      choose p hp hpe using exF
      choose q hq hqe using fun i ↦ ih (G i)
      refine ⟨∑ i, C (B.repr f i) * (p i * q i), ?_, ?_⟩
      · change _ ∈ homogeneousSubmodule (Fin d.n) ℂ (m+1)
        apply Submodule.sum_mem
        intro i _
        change (C (B.repr f i) * (p i * q i)).IsHomogeneous (m+1)
        simpa only [add_comm 1 m,zero_add] using (isHomogeneous_C (Fin d.n) (B.repr f i)).mul ((hp i).mul (hq i))
      · have he := congrArg Subtype.val (B.sum_repr f)
        simp only [Submodule.coe_sum,Submodule.coe_smul,B,coe_basisOfLinearIndependentOfCardEqFinrank',W] at he
        simpa only [map_sum,eC,map_mul,hpe,hqe,B,coe_basisOfLinearIndependentOfCardEqFinrank',W] using he

end FormalNeighborhoods
