module

public import FormalNeighborhoods.Naturality.Pole.Transform

/-! The two weighted deck equations on the numerator imply the equations
for every lattice element, independently at each order. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d d' : Data} {h : Walls d} {h' : Walls d'} {μ ν : ℝ} {m : ℕ}

open CategoryTheory TauCeti
variable {Y Y' : ℕ ⥤ ComplexAnalyticSpace.{0}}
    {P : Cylinder d Y} {Q : Cylinder d' Y'}
    {s : HarmonicChart h μ} {t : HarmonicChart h' ν}
    {L : formalPlane ⟶ formalPlane} {A : Marking d d'}


/-- The automorphy law of the coefficient of degree `i` in a numerator with pole bound `a`. -/
def PoleLaw (d : Data) (a i : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ l z, d.factor l z ^ i * f (d.shift l z) = d.factor l z ^ a * f z

/-- The automorphy laws for all coefficients of a pole numerator strictly below the cutoff. -/
def PoleLaws (d : Data) (a M : ℕ) (F : Series) : Prop :=
  ∀ i < M, PoleLaw d a i (coeff i F)

variable {a i M : ℕ} {F G : Series}

theorem poleLaw_generators (f : ℂ → ℂ) (l : ℤ × ℤ) (z : ℂ) :
    d.factor l z ^ i * f (d.shift l z) = d.factor l z ^ a * f z ↔
      f (d.shift l z) = (d.factor l z ^ a / d.factor l z ^ i) * f z := by
  have hn : d.factor l z ≠ 0 := thetaFactor_ne_zero _ _ _
  rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero i hn),mul_comm (f _)]

theorem poleLaw_of_generators {f : ℂ → ℂ}
    (h₁ : ∀ z, d.factor (1,0) z ^ i * f (d.shift (1,0) z) = d.factor (1,0) z ^ a * f z)
    (h₂ : ∀ z, d.factor (0,1) z ^ i * f (d.shift (0,1) z) = d.factor (0,1) z ^ a * f z) :
    PoleLaw d a i f := by
  let R (l : ℤ × ℤ) (z : ℂ) := d.factor l z ^ a / d.factor l z ^ i
  have hmul (l k : ℤ × ℤ) (z : ℂ) : R (l+k) z = R l (d.shift k z) * R k z := by
    have e : d.factor (l+k) z = d.factor l (d.shift k z) * d.factor k z := by
      simp only [Data.factor,Data.shift,Prod.fst_add,Prod.snd_add,thetaFactor_add]
    unfold R
    rw [e,mul_pow,mul_pow,div_mul_div_comm]
  have hshift (l k : ℤ × ℤ) (z : ℂ) : d.shift (l+k) z = d.shift l (d.shift k z) := by
    simp [Data.shift]; ring
  let ok (l : ℤ × ℤ) := ∀ z, f (d.shift l z) = R l z * f z
  have hz : ok 0 := by intro z; simp [R,Data.shift,Data.factor,thetaFactor_def]
  have hadd {l k} (hl : ok l) (hk : ok k) : ok (l+k) := by
    intro z
    rw [hshift,hl,hk,hmul,mul_assoc]
  have hm {l} (hl : ok l) (n : ℤ) : ok (n • l) := by
    have hn : ok (-l) := by
      intro z
      have he := hz z
      rw [← add_neg_cancel l,hshift,hl,hmul,mul_assoc] at he
      have hu : d.factor l (d.shift (-l) z) ≠ 0 := thetaFactor_ne_zero _ _ _
      exact mul_left_cancel₀ (div_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hu)) he
    induction n using Int.induction_on with
    | zero => rwa [zero_smul]
    | succ i ih => rw [add_smul,one_smul]; exact hadd ih hl
    | pred i ih => rw [sub_eq_add_neg,add_smul,neg_one_smul]; exact hadd ih hn
  have h₁' : ok (1,0) := fun z ↦ (poleLaw_generators f _ _).mp (h₁ z)
  have h₂' : ok (0,1) := fun z ↦ (poleLaw_generators f _ _).mp (h₂ z)
  intro l z
  apply (poleLaw_generators _ _ _).mpr
  have he := hadd (hm h₁' l.1) (hm h₂' l.2)
  rw [show l.1 • ((1,0) : ℤ × ℤ) + l.2 • ((0,1) : ℤ × ℤ) = l by ext <;> simp] at he
  exact he z

theorem poleLaws_iff :
    PoleLaws d a M F ↔
      JetEq M (C (d.factor (1,0)) ^ a * F) (deckPull d (1,0) F) ∧
      JetEq M (C (d.factor (0,1)) ^ a * F) (deckPull d (0,1) F) := by
  have he (l : ℤ × ℤ) :
      JetEq M (C (d.factor l) ^ a * F) (deckPull d l F) ↔
        ∀ i < M, ∀ z, d.factor l z ^ i * coeff i F (d.shift l z) =
          d.factor l z ^ a * coeff i F z := by
    simp only [JetEq,← map_pow,coeff_C_mul,deckPull,coeff_mk,funext_iff,Pi.mul_apply,Pi.pow_apply]
    exact ⟨fun h i hi z ↦ (h i hi z).symm,fun h i hi z ↦ (h i hi z).symm⟩
  rw [he,he]
  exact ⟨fun e ↦ ⟨fun i hi ↦ e i hi _,fun i hi ↦ e i hi _⟩,fun e i hi ↦
    poleLaw_of_generators (e.1 i hi) (e.2 i hi)⟩

theorem PoleLaw.map {g : ℂ → ℂ} (hg : PoleLaw d' a i g) (A : Marking d d') :
    PoleLaw d a i (fun z ↦ A.r z ^ i * g (A.point z) / A.r z ^ a) := by
  intro l z
  have hn := A.unit z
  have hn' := A.unit (d.shift l z)
  have he : A.r (d.shift l z) * d.factor l z = d'.factor (A.L l) (A.point z) * A.r z := A.normal l z
  have h := hg (A.L l) (A.point z)
  dsimp only
  rw [show A.point (d.shift l z) = d'.shift (A.L l) (A.point z) from A.base l z]
  rw [← mul_div_assoc,← mul_div_assoc,div_eq_div_iff (pow_ne_zero _ hn') (pow_ne_zero _ hn)]
  calc
    _ = (A.r (d.shift l z) * d.factor l z)^i * g (d'.shift (A.L l) (A.point z)) * A.r z^a := by
      rw [mul_pow]; ring
    _ = (A.r (d.shift l z) * d.factor l z)^a * g (A.point z) * A.r z^i := by
      rw [he,mul_pow,mul_pow]
      linear_combination A.r z ^ i * A.r z ^ a * h
    _ = _ := by rw [mul_pow]; ring

theorem PoleLaws.map (hg : PoleLaws d' a M G)
    (he : JetEq M (C A.r ^ a * F) (A.transport G)) :
    PoleLaws d a M F := by
  intro i hi
  have eq : coeff i F = fun z ↦ A.r z ^ i * coeff i G (A.point z) / A.r z ^ a := by
    funext z
    have e := congrFun (he i hi) z
    rw [← map_pow,coeff_C_mul,Pi.mul_apply,Pi.pow_apply,A.coeff_transport] at e
    rw [← e,mul_div_cancel_left₀ _ (pow_ne_zero _ (A.unit z))]
  rw [eq]
  exact (hg i hi).map A

theorem PoleLaw.positive {f : ℂ → ℂ} (hf : PoleLaw d a i f) (hi : i ≤ a) (l : ℤ × ℤ) (z : ℂ) :
    f (d.shift l z) = d.factor l z ^ (a-i) * f z := by
  have hn : d.factor l z ≠ 0 := thetaFactor_ne_zero _ _ _
  rw [(poleLaw_generators _ _ _).mp (hf l z),pow_sub₀ _ hn hi,div_eq_mul_inv]

end FormalNeighborhoods
