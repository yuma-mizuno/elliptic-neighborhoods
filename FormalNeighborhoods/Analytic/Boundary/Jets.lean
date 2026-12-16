module

public import FormalNeighborhoods.Analytic.Equation.Lift
public import FormalNeighborhoods.Formal.EntirePull
public import FormalNeighborhoods.Formal.PullPerturbation

/-!
# Formal coordinates along the theta boundary

Boundary coordinates express lifted weighted generators as the original theta sections in a
varying base frame. Existence, uniqueness and analytic dependence allow the coordinates to be
used in families of weighted equations.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods
open PowerSeries WallConstantTerm

/-- Evaluation of a weighted homogeneous polynomial scales by the scalar raised to its weighted
degree. -/
theorem aeval_weighted_scale {R S ι : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype ι] {w : ι → ℕ} {p : MvPolynomial ι R} {n : ℕ}
    (hp : p.IsWeightedHomogeneous w n) (u : S) (x : ι → S) :
    MvPolynomial.aeval (fun i ↦ u ^ w i * x i) p = u ^ n * MvPolynomial.aeval x p := by
  classical
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, mul_pow,
    Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hw := hp (MvPolynomial.mem_support_iff.mp ha)
  rw [Finsupp.weight_eq_sum] at hw
  simp only [nsmul_eq_mul] at hw
  simp_rw [mul_comm (w _) (a _)]
  rw [show (∑ i, a i * w i) = n from hw]
  ac_rfl

variable {d : Data} {r k : ℕ}

namespace ThetaCone

private theorem tangent_coefficients_unique (D : ThetaCone d r k) (z : ℂ)
    {a b a' b' : ℂ}
    (h : ∀ i, a * ((D.w i : ℂ) * D.x i z) + b * deriv (D.x i) z =
      a' * ((D.w i : ℂ) * D.x i z) + b' * deriv (D.x i) z) :
    a = a' ∧ b = b' := by
  obtain ⟨i,j,hij⟩ := D.tangent_minor z
  have h₁ : (a-a') * ((D.w i : ℂ) * D.x i z * deriv (D.x j) z -
      (D.w j : ℂ) * D.x j z * deriv (D.x i) z) = 0 := by
    linear_combination deriv (D.x j) z * h i - deriv (D.x i) z * h j
  have h₂ : (b-b') * ((D.w i : ℂ) * D.x i z * deriv (D.x j) z -
      (D.w j : ℂ) * D.x j z * deriv (D.x i) z) = 0 := by
    linear_combination ((D.w i : ℂ) * D.x i z) * h j - ((D.w j : ℂ) * D.x j z) * h i
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right hij),
    sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right hij)⟩

private theorem tangent_coefficients_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : ThetaCone d r k) (z : E → ℂ)
    {a b : E → ℂ} {v : Fin r → E → ℂ} {p : E}
    (hz : AnalyticAt ℂ z p) (hv : ∀ i, AnalyticAt ℂ (v i) p)
    (h : ∀ q i, v i q = a q * ((D.w i : ℂ) * D.x i (z q)) + b q * deriv (D.x i) (z q)) :
    AnalyticAt ℂ a p ∧ AnalyticAt ℂ b p := by
  obtain ⟨i,j,hij⟩ := D.tangent_minor (z p)
  let e (i : Fin r) (q : E) := (D.w i : ℂ) * D.x i (z q)
  let f (i : Fin r) (q : E) := deriv (D.x i) (z q)
  let Δ (q : E) := e i q * f j q - e j q * f i q
  have eA (i : Fin r) : AnalyticAt ℂ (e i) p :=
    analyticAt_const.mul (((thetaPiece_mem_iff.mp (D.generator_mem i)).1.analyticAt (z p)).comp hz)
  have fA (i : Fin r) : AnalyticAt ℂ (f i) p :=
    (((thetaPiece_mem_iff.mp (D.generator_mem i)).1.analyticAt (z p)).deriv).comp hz
  have ΔA : AnalyticAt ℂ Δ p := ((eA i).mul (fA j)).sub ((eA j).mul (fA i))
  have hn : ∀ᶠ q in nhds p, Δ q ≠ 0 :=
    ΔA.continuousAt.eventually_ne hij
  constructor
  · refine ((((hv i).mul (fA j)).sub ((hv j).mul (fA i))).div ΔA hij).congr ?_
    filter_upwards [hn] with q hq
    apply (div_eq_iff hq).2
    change v i q * f j q - v j q * f i q = a q * Δ q
    dsimp only [Δ,f,e]
    rw [h q i,h q j]
    ring
  · refine ((((eA i).mul (hv j)).sub ((eA j).mul (hv i))).div ΔA hij).congr ?_
    filter_upwards [hn] with q hq
    apply (div_eq_iff hq).2
    change e i q * v j q - e j q * v i q = b q * Δ q
    dsimp only [Δ,f,e]
    rw [h q i,h q j]
    ring

private structure Frame where
  Z : Series
  V : Series
  u : Series

private def Frame.Leading (z : ℂ → ℂ) (A : Frame) : Prop :=
  coeff 0 A.Z = z ∧ coeff 0 A.V = 0 ∧ coeff 0 A.u = 1

private def Frame.output (w : Fin r → ℕ) (L : Fin r → Series) (A : Frame) :
    Unit ⊕ Fin r → Series :=
  Sum.elim (fun _ ↦ A.u * A.V) (fun i ↦ A.u ^ w i * Series.pull A.Z A.V (L i))

private theorem Frame.output_compatible (w : Fin r → ℕ) {L : Fin r → Series}
    (eL : ∀ i, Entire (L i)) {A : Frame} (hV : coeff 0 A.V = 0)
    {p : MvPolynomial (Unit ⊕ Fin r) ℂ} {n : ℕ} (hp : p.IsWeightedHomogeneous (coneWeights w) n)
    (h : poleNumeratorEval L p = 0) : MvPolynomial.aeval (A.output w L) p = 0 := by
  let F : Unit ⊕ Fin r → Series := Sum.elim (fun _ ↦ X) L
  have eh (l : Unit ⊕ Fin r) : Entire (F l) := by
    rcases l with _ | i
    · exact Entire.X
    · exact eL i
  have hh : MvPolynomial.aeval F p = 0 := h
  have hx : Series.pull A.Z A.V X = A.V := by
    ext j z
    exact Series.pull_X_at (congrFun hV z) j
  have he : A.output w L = fun l ↦
      A.u ^ coneWeights w l * Series.pull A.Z A.V (F l) := by
    funext l
    rcases l with _ | i
    · change _ = A.u ^ (1 : ℕ) * Series.pull A.Z A.V X
      rw [pow_one,hx]
      rfl
    · rfl
  rw [he, aeval_weighted_scale hp, ← Series.pull_aeval_entire hV F eh, hh, Series.pull_zero, mul_zero]

private theorem Frame.output_agree (w : Fin r → ℕ) (L : Fin r → Series) {m : ℕ}
    {A B : Frame} (hZ : AgreeBelow m A.Z B.Z) (hV : AgreeBelow m A.V B.V)
    (hu : AgreeBelow m A.u B.u) (i : Unit ⊕ Fin r) :
    AgreeBelow m (A.output w L i) (B.output w L i) := by
  rcases i with _ | i
  · exact hu.mul hV
  · exact (hu.pow _).mul (Series.pull_agree_coordinates hZ hV _)

private theorem Frame.output_leading (D : ThetaCone d r k) {L : Fin r → Series}
    (hL : ∀ i, coeff 0 (L i) = D.x i) {z : ℂ → ℂ} {A : Frame} (hA : A.Leading z) :
    (fun l ↦ coeff 0 (A.output D.w L l)) = Sum.elim (fun _ ↦ 0) (fun i ↦ D.x i ∘ z) := by
  funext l
  rcases l with _ | i
  · change coeff 0 (A.u * A.V) = 0
    rw [coeff_zero_eq_constantCoeff_apply,map_mul,← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply,hA.2.1,mul_zero]
  · change coeff 0 (A.u ^ D.w i * Series.pull A.Z A.V (L i)) = _
    funext p
    rw [coeff_zero_eq_constantCoeff_apply,map_mul,map_pow,← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply,Pi.mul_apply,Pi.pow_apply]
    rw [hA.2.2,Series.coeff_zero_pull,hA.1,hL]
    change (1 : ℂ) ^ D.w i * D.x i (z p) = D.x i (z p)
    rw [one_pow,one_mul]

private theorem coeff_pow_difference {U V : Series} {m : ℕ} (hm : 0 < m)
    (h : AgreeBelow m U V) (hV : coeff 0 V = 1) (n : ℕ) :
    coeff m (U ^ n) - coeff m (V ^ n) = n • (coeff m U - coeff m V) := by
  have hU := (h 0 hm).trans hV
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ V, coeff_mul_difference_general (h.pow n) h, ih, hU,
      coeff_zero_eq_constantCoeff_apply,map_pow, ← coeff_zero_eq_constantCoeff_apply, hV,
      one_pow,mul_one,mul_one,succ_nsmul]

private theorem Frame.normal_difference {A B : Frame} {m : ℕ}
    (hV : AgreeBelow m A.V B.V) (hu : AgreeBelow m A.u B.u)
    {z : ℂ → ℂ} (hA : A.Leading z) (hB : B.Leading z) :
    coeff m (A.u * A.V) - coeff m (B.u * B.V) = coeff m A.V - coeff m B.V := by
  simp only [coeff_mul_difference_general hu hV, hA.2.1,hB.2.2,mul_zero,mul_one,zero_add]

private theorem Frame.output_difference (D : ThetaCone d r k) {L : Fin r → Series}
    (hL : ∀ i, coeff 0 (L i) = D.x i) {A B : Frame} {m : ℕ} (hm : 0 < m)
    (hZ : AgreeBelow m A.Z B.Z) (hV : AgreeBelow m A.V B.V)
    (hu : AgreeBelow m A.u B.u) {z : ℂ → ℂ} (hA : A.Leading z) (hB : B.Leading z)
    (i : Fin r) (p : ℂ) :
    coeff m (A.output D.w L (Sum.inr i)) p - coeff m (B.output D.w L (Sum.inr i)) p =
      (coeff m A.u p - coeff m B.u p) * ((D.w i : ℂ) * D.x i (z p)) +
      (coeff m A.Z p - coeff m B.Z p) * deriv (D.x i) (z p) +
      (coeff m A.V p - coeff m B.V p) * coeff 1 (L i) (z p) := by
  change coeff m (A.u ^ D.w i * Series.pull A.Z A.V (L i)) p -
      coeff m (B.u ^ D.w i * Series.pull B.Z B.V (L i)) p = _
  have he := congrFun (coeff_mul_difference_general (hu.pow (D.w i))
    (Series.pull_agree_coordinates hZ hV (L i))) p
  rw [coeff_pow_difference hm hu hB.2.2] at he
  have hb : coeff 0 (B.u ^ D.w i) p = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply,map_pow, ← coeff_zero_eq_constantCoeff_apply, hB.2.2]
    simp
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, nsmul_eq_mul, Pi.natCast_apply, hb, mul_one] at he
  rw [Series.coeff_zero_pull, hA.1, hL] at he
  rw [he, Series.coeff_pull_linear_update hm hZ hV hB.2.1 p, hB.1, hL]
  ring

private def Frame.addAt (A : Frame) (m : ℕ) (Z V u : ℂ → ℂ) : Frame :=
  ⟨A.Z + monomial m Z, A.V + monomial m V, A.u + monomial m u⟩

private theorem agree_addAt (F : Series) (m : ℕ) (f : ℂ → ℂ) :
    AgreeBelow m (F + monomial m f) F := by
  intro j hj
  simp [coeff_monomial,hj.ne]

private theorem coeff_addAt (F : Series) (m : ℕ) (f : ℂ → ℂ) :
    coeff m (F + monomial m f) - coeff m F = f := by
  rw [map_add,coeff_monomial_same,add_sub_cancel_left]

private theorem Frame.addAt_leading {A : Frame} {z : ℂ → ℂ} (hA : A.Leading z)
    {m : ℕ} (hm : 0 < m) (Z V u : ℂ → ℂ) : (A.addAt m Z V u).Leading z :=
  ⟨(agree_addAt A.Z m Z 0 hm).trans hA.1,
    (agree_addAt A.V m V 0 hm).trans hA.2.1,
    (agree_addAt A.u m u 0 hm).trans hA.2.2⟩

private theorem Frame.output_addAt_normal (D : ThetaCone d r k) (L : Fin r → Series)
    {A : Frame} {z : ℂ → ℂ} (hA : A.Leading z) {m : ℕ} (hm : 0 < m) (Z V u : ℂ → ℂ) :
    coeff m ((A.addAt m Z V u).output D.w L (Sum.inl ())) -
      coeff m (A.output D.w L (Sum.inl ())) = V := by
  rw [Frame.output, Sum.elim_inl, Frame.output, Sum.elim_inl,
    Frame.normal_difference (agree_addAt A.V m V) (agree_addAt A.u m u)
      (A.addAt_leading hA hm Z V u) hA]
  exact coeff_addAt A.V m V

private theorem Frame.output_addAt_tangent (D : ThetaCone d r k) {L : Fin r → Series}
    (hL : ∀ i, coeff 0 (L i) = D.x i) {A : Frame} {z : ℂ → ℂ} (hA : A.Leading z)
    {m : ℕ} (hm : 0 < m) (Z u : ℂ → ℂ) (i : Fin r) (p : ℂ) :
    coeff m ((A.addAt m Z 0 u).output D.w L (Sum.inr i)) p -
      coeff m (A.output D.w L (Sum.inr i)) p =
      u p * ((D.w i : ℂ) * D.x i (z p)) + Z p * deriv (D.x i) (z p) := by
  rw [Frame.output_difference D hL hm (agree_addAt A.Z m Z) (agree_addAt A.V m 0)
    (agree_addAt A.u m u) (A.addAt_leading hA hm Z 0 u) hA]
  have h (F : Series) (f : ℂ → ℂ) :
      coeff m (F + monomial m f) p - coeff m F p = f p := congrFun (coeff_addAt F m f) p
  simp only [Frame.addAt, h,Pi.zero_apply,zero_mul,add_zero]

private theorem Frame.residual_tangent (D : ThetaCone d r k)
    {L : Fin r → Series} (eL : ∀ i, Entire (L i)) (hL : ∀ i, coeff 0 (L i) = D.x i)
    {G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ}
    (hg : ∀ j, (G j).IsWeightedHomogeneous (coneWeights D.w) (D.e j))
    (hg₀ : ∀ j, specializeNormal r (G j) = D.R j)
    (hLG : ∀ j, poleNumeratorEval L (G j) = 0)
    {A : Frame} {z : ℂ → ℂ} (hA : A.Leading z)
    {x : Unit ⊕ Fin r → Series} {m : ℕ} (hm : 0 < m)
    (hx : ∀ l, AgreeBelow m (A.output D.w L l) (x l))
    (hGx : ∀ j, AgreeBelow (m+1) (MvPolynomial.aeval x (G j)) 0)
    (hs : coeff m (A.output D.w L (Sum.inl ())) = coeff m (x (Sum.inl ())))
    (p : ℂ) :
    D.jacobianAt (z p) (fun i ↦ coeff m (x (Sum.inr i)) p -
      coeff m (A.output D.w L (Sum.inr i)) p) = 0 := by
  classical
  funext j
  have he := congrFun (coeff_polyEval_sub hm hx (G j)) p
  rw [A.output_compatible D.w eL hA.2.1 (hg j) (hLG j),
    hGx j m (Nat.lt_succ_self m), map_zero, sub_self, Frame.output_leading D hL hA] at he
  have hs' (l : Unit) : coeff m (A.output D.w L (Sum.inl l)) = coeff m (x (Sum.inl l)) := by
    cases l
    exact hs
  simp only [Finset.sum_apply,Pi.mul_apply,Pi.sub_apply,Pi.zero_apply,
    Fintype.sum_sum_type, hs',sub_self,mul_zero,Finset.sum_const_zero,zero_add] at he
  have hd (i : Fin r) :
      MvPolynomial.aeval (Sum.elim (fun _ ↦ 0) (fun l ↦ D.x l ∘ z))
          (MvPolynomial.pderiv (Sum.inr i) (G j)) p =
        MvPolynomial.eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x (MvPolynomial.pderiv i (D.R j)) (z p) := by
    rw [specializeNormal_eval, ← pderiv_specializeNormal, hg₀ j]
    exact (evaluate_functions_at (fun l ↦ D.x l ∘ z) _ p).trans
      (evaluate_functions_at D.x _ (z p)).symm
  simp only [hd] at he
  rw [jacobianAt_apply, Pi.zero_apply, ← neg_eq_zero]
  rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl]
  · exact he.symm
  · intro i _
    ring

private theorem Frame.unique_coeff (D : ThetaCone d r k) {L : Fin r → Series}
    (hL : ∀ i, coeff 0 (L i) = D.x i) {A B : Frame} {z : ℂ → ℂ}
    (hA : A.Leading z) (hB : B.Leading z) {m : ℕ} (hm : 0 < m)
    (hZ : AgreeBelow m A.Z B.Z) (hV : AgreeBelow m A.V B.V)
    (hu : AgreeBelow m A.u B.u)
    (h : ∀ l, coeff m (A.output D.w L l) = coeff m (B.output D.w L l)) :
    coeff m A.Z = coeff m B.Z ∧ coeff m A.V = coeff m B.V ∧ coeff m A.u = coeff m B.u := by
  have h₀ := Frame.normal_difference hV hu hA hB
  have hx : coeff m A.V = coeff m B.V := by
    have he := h (Sum.inl ())
    change coeff m (A.u * A.V) = coeff m (B.u * B.V) at he
    rwa [he, sub_self, eq_comm, sub_eq_zero] at h₀
  have hy (p : ℂ) (i : Fin r) :
      coeff m A.u p * ((D.w i : ℂ) * D.x i (z p)) + coeff m A.Z p * deriv (D.x i) (z p) =
        coeff m B.u p * ((D.w i : ℂ) * D.x i (z p)) + coeff m B.Z p * deriv (D.x i) (z p) := by
    have he := Frame.output_difference D hL hm hZ hV hu hA hB i p
    rw [h (Sum.inr i), sub_self, hx, sub_self, zero_mul, add_zero] at he
    linear_combination -he
  exact ⟨funext fun p ↦ (tangent_coefficients_unique D (z p) (hy p)).2, hx,
    funext fun p ↦ (tangent_coefficients_unique D (z p) (hy p)).1⟩

private def Frame.Truncated (m : ℕ) (A : Frame) : Prop :=
  ∀ l > m, coeff l A.Z = 0 ∧ coeff l A.V = 0 ∧ coeff l A.u = 0

private def Frame.Hol (p : ℂ) (A : Frame) : Prop :=
  A.Z ∈ Series.coeffsAnalytic p ∧ A.V ∈ Series.coeffsAnalytic p ∧ A.u ∈ Series.coeffsAnalytic p

private theorem Frame.addAt_truncated {A : Frame} {m : ℕ} (hA : A.Truncated m)
    {n : ℕ} (hn : m ≤ n) (Z V u : ℂ → ℂ) : (A.addAt n Z V u).Truncated n := by
  intro l hl
  have h := hA l (hn.trans_lt hl)
  exact ⟨by simp [Frame.addAt,coeff_monomial,hl.ne',h.1],
    by simp [Frame.addAt,coeff_monomial,hl.ne',h.2.1],
    by simp [Frame.addAt,coeff_monomial,hl.ne',h.2.2]⟩

private theorem Frame.addAt_hol {A : Frame} {p : ℂ} (hA : A.Hol p)
    (m : ℕ) {Z V u : ℂ → ℂ} (hZ : AnalyticAt ℂ Z p) (hV : AnalyticAt ℂ V p)
    (hu : AnalyticAt ℂ u p) : (A.addAt m Z V u).Hol p := by
  have h (f : ℂ → ℂ) (hf : AnalyticAt ℂ f p) : monomial m f ∈ Series.coeffsAnalytic p := by
    intro j
    rw [coeff_monomial]
    split_ifs
    · exact hf
    · exact analyticAt_const
  exact ⟨(Series.coeffsAnalytic p).add_mem hA.1 (h Z hZ),
    (Series.coeffsAnalytic p).add_mem hA.2.1 (h V hV),
    (Series.coeffsAnalytic p).add_mem hA.2.2 (h u hu)⟩

private theorem Frame.output_hol (w : Fin r → ℕ) {L : Fin r → Series} (eL : ∀ i, Entire (L i))
    {A : Frame} {p : ℂ} (hA : A.Hol p) (l : Unit ⊕ Fin r) :
    A.output w L l ∈ Series.coeffsAnalytic p := by
  cases l with
  | inl l => exact (Series.coeffsAnalytic p).mul_mem hA.2.2 hA.2.1
  | inr i =>
    exact (Series.coeffsAnalytic p).mul_mem ((Series.coeffsAnalytic p).pow_mem hA.2.2 _)
      (Series.analytic_coeff_pull hA.1 hA.2.1 (fun j ↦ eL i j _))

private theorem Frame.exists_next (D : ThetaCone d r k)
    {L : Fin r → Series} (eL : ∀ i, Entire (L i)) (hL : ∀ i, coeff 0 (L i) = D.x i)
    {G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ}
    (hg : ∀ j, (G j).IsWeightedHomogeneous (coneWeights D.w) (D.e j))
    (hg₀ : ∀ j, specializeNormal r (G j) = D.R j)
    (hLG : ∀ j, poleNumeratorEval L (G j) = 0)
    {A : Frame} {z : ℂ → ℂ} (hA : A.Leading z)
    {x : Unit ⊕ Fin r → Series} {m : ℕ}
    (hTr : A.Truncated m)
    (hx : ∀ l, AgreeBelow (m+1) (A.output D.w L l) (x l))
    (hGx : ∀ j, AgreeBelow (m+2) (MvPolynomial.aeval x (G j)) 0) :
    ∃ B : Frame, B.Leading z ∧ B.Truncated (m+1) ∧
      (∀ l, AgreeBelow (m+2) (B.output D.w L l) (x l)) ∧
      ∀ p, AnalyticAt ℂ z p → A.Hol p →
        (∀ l, AnalyticAt ℂ (coeff (m+1) (x l)) p) → B.Hol p := by
  let n := m+1
  have hn : 0 < n := Nat.zero_lt_succ _
  let v := coeff n (x (Sum.inl ())) - coeff n (A.output D.w L (Sum.inl ()))
  let A' := A.addAt n 0 v 0
  have hA' : A'.Leading z := A.addAt_leading hA hn 0 v 0
  have hAn (l : Unit ⊕ Fin r) : AgreeBelow n (A'.output D.w L l) (x l) :=
    (Frame.output_agree D.w L (agree_addAt A.Z n 0) (agree_addAt A.V n v)
      (agree_addAt A.u n 0) l).trans (hx l)
  have hv : coeff n (A'.output D.w L (Sum.inl ())) = coeff n (x (Sum.inl ())) := by
    have he := Frame.output_addAt_normal D L hA hn 0 v 0
    exact sub_left_inj.mp he
  let w (i : Fin r) := coeff n (x (Sum.inr i)) - coeff n (A'.output D.w L (Sum.inr i))
  have hker (p : ℂ) : D.jacobianAt (z p) (fun i ↦ w i p) = 0 :=
    Frame.residual_tangent D eL hL hg hg₀ hLG hA' hn hAn hGx hv p
  choose u Z hW using (fun p ↦ D.tangent_at (z p) (fun i ↦ w i p) (hker p))
  let B := A'.addAt n Z 0 u
  refine ⟨B, A'.addAt_leading hA' hn Z 0 u, ?_, ?_, ?_⟩
  · exact (A'.addAt_truncated (A.addAt_truncated hTr (Nat.le_succ m) 0 v 0)
      le_rfl Z 0 u)
  · intro l j hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | hEq
    · exact ((Frame.output_agree D.w L (agree_addAt A'.Z n Z) (agree_addAt A'.V n 0)
        (agree_addAt A'.u n u) l).trans (hAn l)) j hlt
    · subst j
      cases l with
      | inl l =>
        cases l
        have he := Frame.output_addAt_normal D L hA' hn Z 0 u
        exact (sub_eq_zero.mp he).trans hv
      | inr i =>
        funext p
        have he := Frame.output_addAt_tangent D hL hA' hn Z u i p
        rw [← hW p i] at he
        exact sub_left_inj.mp he
  · intro p hz hAh hxh
    have hAv : AnalyticAt ℂ v p := (hxh (Sum.inl ())).sub (A.output_hol D.w eL hAh _ n)
    have hA'h : A'.Hol p := A.addAt_hol hAh n analyticAt_const hAv analyticAt_const
    have hWa (i : Fin r) : AnalyticAt ℂ (w i) p :=
      (hxh (Sum.inr i)).sub (A'.output_hol D.w eL hA'h _ n)
    have hT := tangent_coefficients_analytic D z hz hWa hW
    exact A'.addAt_hol hA'h n hT.2 analyticAt_const hT.1

private def Frame.Fits (D : ThetaCone d r k) (L : Fin r → Series) (m : ℕ)
    (z : ℂ → ℂ) (x : Unit ⊕ Fin r → Series) (A : Frame) : Prop :=
  A.Leading z ∧ A.Truncated m ∧ ∀ l, AgreeBelow (m+1) (A.output D.w L l) (x l)

private theorem Frame.agree_of_output_agree (D : ThetaCone d r k) {L : Fin r → Series}
    (hL : ∀ i, coeff 0 (L i) = D.x i) {z : ℂ → ℂ} {m : ℕ} {A B : Frame}
    (hA : A.Leading z) (hB : B.Leading z)
    (h : ∀ l, AgreeBelow m (A.output D.w L l) (B.output D.w L l)) :
    ∀ n < m, coeff n A.Z = coeff n B.Z ∧ coeff n A.V = coeff n B.V ∧
      coeff n A.u = coeff n B.u := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hn₀
    · exact ⟨hA.1.trans hB.1.symm, hA.2.1.trans hB.2.1.symm, hA.2.2.trans hB.2.2.symm⟩
    exact Frame.unique_coeff D hL hA hB hn₀ (fun i hi ↦ (ih i hi (hi.trans hn)).1)
      (fun i hi ↦ (ih i hi (hi.trans hn)).2.1) (fun i hi ↦ (ih i hi (hi.trans hn)).2.2)
      (fun l ↦ h l n hn)

private theorem Frame.ext_coeff {A B : Frame}
    (he : ∀ n, coeff n A.Z = coeff n B.Z ∧ coeff n A.V = coeff n B.V ∧
      coeff n A.u = coeff n B.u) : A = B := by
  have hZ : A.Z = B.Z := PowerSeries.ext fun n ↦ (he n).1
  have hV : A.V = B.V := PowerSeries.ext fun n ↦ (he n).2.1
  have hu : A.u = B.u := PowerSeries.ext fun n ↦ (he n).2.2
  cases A
  cases B
  congr

private theorem Frame.fits_unique (D : ThetaCone d r k) {L : Fin r → Series}
    (hL : ∀ i, coeff 0 (L i) = D.x i) {z : ℂ → ℂ} {m : ℕ}
    {x : Unit ⊕ Fin r → Series} {A B : Frame}
    (hA : A.Fits D L m z x) (hB : B.Fits D L m z x) : A = B := by
  apply Frame.ext_coeff
  intro n
  by_cases hn : m < n
  · exact ⟨(hA.2.1 n hn).1.trans (hB.2.1 n hn).1.symm,
      (hA.2.1 n hn).2.1.trans (hB.2.1 n hn).2.1.symm,
      (hA.2.1 n hn).2.2.trans (hB.2.1 n hn).2.2.symm⟩
  exact Frame.agree_of_output_agree D hL hA.1 hB.1
    (fun l ↦ (hA.2.2 l).trans (hB.2.2 l).symm) n (by omega)

private theorem Frame.exists_fit (D : ThetaCone d r k)
    {L : Fin r → Series} (eL : ∀ i, Entire (L i)) (hL : ∀ i, coeff 0 (L i) = D.x i)
    {G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ}
    (hg : ∀ j, (G j).IsWeightedHomogeneous (coneWeights D.w) (D.e j))
    (hg₀ : ∀ j, specializeNormal r (G j) = D.R j)
    (hLG : ∀ j, poleNumeratorEval L (G j) = 0)
    {z : ℂ → ℂ} {x : Unit ⊕ Fin r → Series}
    (hx : (fun l ↦ coeff 0 (x l)) = Sum.elim (fun _ ↦ 0) (fun i ↦ D.x i ∘ z))
    (m : ℕ)
    (hGx : ∀ j, AgreeBelow (m+1) (MvPolynomial.aeval x (G j)) 0) :
    ∃ A : Frame, A.Fits D L m z x ∧
      ∀ p, AnalyticAt ℂ z p → (∀ l j, j ≤ m → AnalyticAt ℂ (coeff j (x l)) p) → A.Hol p := by
  induction m with
  | zero =>
    let A : Frame := ⟨C z, 0, 1⟩
    have hA : A.Leading z := by simp [Frame.Leading,A]
    refine ⟨A, ⟨hA, ?_, ?_⟩, ?_⟩
    · intro l hl
      simp [A, coeff_C,coeff_one,hl.ne']
    · intro l
      apply (agreeBelow_one_iff _ _).mpr
      exact congrFun ((Frame.output_leading D hL hA).trans hx.symm) l
    · intro p hz _
      refine ⟨?_,(Series.coeffsAnalytic p).zero_mem,(Series.coeffsAnalytic p).one_mem⟩
      intro j
      change AnalyticAt ℂ (coeff j (C z)) p
      rw [coeff_C]
      by_cases hj : j = 0
      · rw [ite_eq_left hj]
        exact hz
      · rw [ite_eq_right hj]
        exact analyticAt_const
  | succ m ih =>
    obtain ⟨A,hA,hAh⟩ := ih (fun j ↦ (hGx j).mono (by omega))
    obtain ⟨B,hB,hBt,hBx,hBh⟩ := Frame.exists_next D eL hL hg hg₀ hLG hA.1 hA.2.1 hA.2.2 hGx
    exact ⟨B, ⟨hB,hBt,hBx⟩, fun p hp h ↦
      hBh p hp (hAh p hp fun l j hj ↦ h l j (by omega)) (fun l ↦ h l (m+1) le_rfl)⟩

private theorem Frame.exists_fit_full (D : ThetaCone d r k)
    {L : Fin r → Series} (eL : ∀ i, Entire (L i)) (hL : ∀ i, coeff 0 (L i) = D.x i)
    {G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ}
    (hg : ∀ j, (G j).IsWeightedHomogeneous (coneWeights D.w) (D.e j))
    (hg₀ : ∀ j, specializeNormal r (G j) = D.R j)
    (hLG : ∀ j, poleNumeratorEval L (G j) = 0)
    {z : ℂ → ℂ} {x : Unit ⊕ Fin r → Series}
    (hx : (fun l ↦ coeff 0 (x l)) = Sum.elim (fun _ ↦ 0) (fun i ↦ D.x i ∘ z))
    (hGx : ∀ j, MvPolynomial.aeval x (G j) = 0) :
    ∃ A : Frame, A.Leading z ∧ A.output D.w L = x ∧
      ∀ p, AnalyticAt ℂ z p → (∀ l j, AnalyticAt ℂ (coeff j (x l)) p) → A.Hol p := by
  choose F hF hFa using fun m ↦ Frame.exists_fit D eL hL hg hg₀ hLG hx m
    (fun j l hl ↦ congrArg (coeff l) (hGx j))
  have hAgree (m n : ℕ) (hmn : m ≤ n) (i : ℕ) (hi : i < m+1) :
      coeff i (F n).Z = coeff i (F m).Z ∧ coeff i (F n).V = coeff i (F m).V ∧
        coeff i (F n).u = coeff i (F m).u :=
    Frame.agree_of_output_agree D hL (hF n).1 (hF m).1
      (fun l ↦ ((hF n).2.2 l |>.mono (by omega)).trans ((hF m).2.2 l).symm) i hi
  let A : Frame := ⟨PowerSeries.mk fun i ↦ coeff i (F i).Z,
    PowerSeries.mk fun i ↦ coeff i (F i).V, PowerSeries.mk fun i ↦ coeff i (F i).u⟩
  have hA (i : ℕ) : coeff i A.Z = coeff i (F i).Z ∧ coeff i A.V = coeff i (F i).V ∧
      coeff i A.u = coeff i (F i).u := by simp [A]
  refine ⟨A, ⟨(hA 0).1.trans (hF 0).1.1, (hA 0).2.1.trans (hF 0).1.2.1,
    (hA 0).2.2.trans (hF 0).1.2.2⟩,?_,?_⟩
  · funext l
    apply PowerSeries.ext
    intro n
    have hAF (i : ℕ) (hi : i < n+1) : coeff i A.Z = coeff i (F n).Z ∧
        coeff i A.V = coeff i (F n).V ∧ coeff i A.u = coeff i (F n).u := by
      have h := hAgree i n (by omega) i (Nat.lt_succ_self _)
      exact ⟨(hA i).1.trans h.1.symm, (hA i).2.1.trans h.2.1.symm, (hA i).2.2.trans h.2.2.symm⟩
    exact ((Frame.output_agree D.w L (fun i hi ↦ (hAF i hi).1)
      (fun i hi ↦ (hAF i hi).2.1) (fun i hi ↦ (hAF i hi).2.2) l).trans
      ((hF n).2.2 l)) n (Nat.lt_succ_self _)
  · intro p hp h
    have hh (n : ℕ) : (F n).Hol p := hFa n p hp fun l j _ ↦ h l j
    exact ⟨fun j ↦ (hA j).1.symm ▸ (hh j).1 j, fun j ↦ (hA j).2.1.symm ▸ (hh j).2.1 j,
      fun j ↦ (hA j).2.2.symm ▸ (hh j).2.2 j⟩

/-- Formal coordinates assembled from the unique boundary jets. -/
theorem exists_formal_boundary_coordinates (D : ThetaCone d r k)
    {L : Fin r → Series} (eL : ∀ i, Entire (L i)) (hL : ∀ i, coeff 0 (L i) = D.x i)
    {G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ}
    (hg : ∀ j, (G j).IsWeightedHomogeneous (coneWeights D.w) (D.e j))
    (hg₀ : ∀ j, specializeNormal r (G j) = D.R j)
    (hLG : ∀ j, poleNumeratorEval L (G j) = 0)
    (z : ℂ → ℂ) (s : Series) (y : Fin r → Series) (hs : coeff 0 s = 0)
    (hy : ∀ i, coeff 0 (y i) = D.x i ∘ z)
    (hGx : ∀ j, MvPolynomial.aeval (Sum.elim (fun _ ↦ s) y) (G j) = 0) :
    ∃ (Z V u : Series), (coeff 0 Z = z ∧ coeff 0 V = 0 ∧ coeff 0 u = 1 ∧ s = u * V ∧
      (∀ i, y i = u ^ D.w i * Series.pull Z V (L i))) ∧
      (∀ p, AnalyticAt ℂ z p → (∀ j, AnalyticAt ℂ (coeff j s) p) →
        (∀ i j, AnalyticAt ℂ (coeff j (y i)) p) →
          Z ∈ Series.coeffsAnalytic p ∧ V ∈ Series.coeffsAnalytic p ∧ u ∈ Series.coeffsAnalytic p) := by
  have hx : (fun l ↦ coeff 0 (Sum.elim (fun _ : Unit ↦ s) y l)) =
      Sum.elim (fun _ ↦ 0) (fun i ↦ D.x i ∘ z) := by
    funext l
    cases l with
    | inl l => exact hs
    | inr i => exact hy i
  obtain ⟨A,hA,hX,hAh⟩ := Frame.exists_fit_full D eL hL hg hg₀ hLG hx hGx
  exact ⟨A.Z,A.V,A.u, ⟨hA.1,hA.2.1,hA.2.2,(congrFun hX (Sum.inl ())).symm,
    fun i ↦ (congrFun hX (Sum.inr i)).symm⟩,
    fun p hz hs hy ↦ hAh p hz (by rintro (_|i) j; exact hs j; exact hy i j)⟩

/-- The boundary leading terms and full coordinate equations determine each coordinate. -/
theorem formal_boundary_coordinates_unique (D : ThetaCone d r k)
    {L : Fin r → Series} (hL : ∀ i, coeff 0 (L i) = D.x i)
    {Z V u Z' V' u' : Series} (hZ : coeff 0 Z = coeff 0 Z') (hV : coeff 0 V = 0)
    (hV' : coeff 0 V' = 0) (hu : coeff 0 u = 1) (hu' : coeff 0 u' = 1)
    (hs : u * V = u' * V')
    (hy : ∀ i, u ^ D.w i * Series.pull Z V (L i) = u' ^ D.w i * Series.pull Z' V' (L i)) :
    Z = Z' ∧ V = V' ∧ u = u' := by
  let A : Frame := ⟨Z,V,u⟩
  let B : Frame := ⟨Z',V',u'⟩
  have e : A.output D.w L = B.output D.w L := by
    funext l
    cases l with
    | inl l => exact hs
    | inr i => exact hy i
  have he : A = B := Frame.ext_coeff fun n ↦
    Frame.agree_of_output_agree D hL
      (z := coeff 0 Z') (A := A) (B := B) ⟨hZ,hV,hu⟩ ⟨rfl,hV',hu'⟩
      (fun l j _ ↦ congrArg (coeff j) (congrFun e l)) n (Nat.lt_succ_self _)
  exact ⟨congrArg Frame.Z he,congrArg Frame.V he,congrArg Frame.u he⟩

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

private def truncateSeries (m : ℕ) (F : Series) : Series :=
  PowerSeries.mk fun j ↦ if j < m then coeff j F else 0

private theorem truncateSeries_agree (m : ℕ) (F : Series) :
    AgreeBelow m F (truncateSeries m F) := by
  intro j hj
  simp [truncateSeries, hj]

private theorem truncateSeries_top (m : ℕ) (F : Series) :
    coeff m (truncateSeries m F) = 0 := by simp [truncateSeries]

private theorem truncateSeries_analytic {F : P → Series} {p : P} {m : ℕ}
    (hF : ∀ j < m, ∀ z, AnalyticAt ℂ (fun q : P × ℂ ↦ coeff j (F q.1) q.2) (p,z)) :
    JointAnalyticAt (fun t ↦ truncateSeries m (F t)) p := by
  intro j z
  by_cases hj : j < m
  · simpa only [truncateSeries,coeff_mk,ite_eq_left hj] using hF j hj z
  · simp only [truncateSeries,coeff_mk,ite_eq_right hj,Pi.zero_apply]
    exact analyticAt_const

private theorem Frame.output_analytic (D : ThetaCone d r k) {p : P} {A : P → Frame}
    (eA : JointAnalyticAt (fun t ↦ (A t).Z) p ∧ JointAnalyticAt (fun t ↦ (A t).V) p ∧
      JointAnalyticAt (fun t ↦ (A t).u) p)
    {L : P → Fin r → Series} (eL : ∀ i, JointAnalyticAt (fun t ↦ L t i) p)
    (l : Unit ⊕ Fin r) : JointAnalyticAt (fun t ↦ (A t).output D.w (L t) l) p := by
  cases l with
  | inl l => exact eA.2.2.mul eA.2.1
  | inr i => exact (eA.2.2.pow _).mul (eA.1.pull eA.2.1 (eL i))

/-- In the boundary-coordinate equations the normal coefficient is recovered first.
The two remaining coefficients then solve the tangent-minor equations. Both
operations preserve joint analyticity in the boundary point and parameters. -/
theorem formal_boundary_coordinates_analytic (D : ThetaCone d r k)
    {p : P} {L : P → Fin r → Series} (eL : ∀ i, JointAnalyticAt (fun t ↦ L t i) p)
    (hL : ∀ t i, coeff 0 (L t i) = D.x i)
    {z : P → ℂ → ℂ} (ez : ∀ w, AnalyticAt ℂ (fun q : P × ℂ ↦ z q.1 q.2) (p,w))
    {s : P → Series} (es : JointAnalyticAt s p)
    {y : P → Fin r → Series} (ey : ∀ i, JointAnalyticAt (fun t ↦ y t i) p)
    {Z V u : P → Series} (hZ : ∀ t, coeff 0 (Z t) = z t)
    (hV : ∀ t, coeff 0 (V t) = 0) (hu : ∀ t, coeff 0 (u t) = 1)
    (hs : ∀ t, s t = u t * V t)
    (hy : ∀ t i, y t i = u t ^ D.w i * Series.pull (Z t) (V t) (L t i)) :
    JointAnalyticAt Z p ∧ JointAnalyticAt V p ∧ JointAnalyticAt u p := by
  let A (t : P) : Frame := ⟨Z t,V t,u t⟩
  have hA (t : P) : (A t).Leading (z t) := ⟨hZ t,hV t,hu t⟩
  have hOutput₀ (t : P) : (A t).output D.w (L t) (Sum.inl ()) = s t := (hs t).symm
  have hOutput (t : P) (i : Fin r) : (A t).output D.w (L t) (Sum.inr i) = y t i := (hy t i).symm
  have hAn (m : ℕ) : ∀ w,
      AnalyticAt ℂ (fun q : P × ℂ ↦ coeff m (Z q.1) q.2) (p,w) ∧
      AnalyticAt ℂ (fun q : P × ℂ ↦ coeff m (V q.1) q.2) (p,w) ∧
      AnalyticAt ℂ (fun q : P × ℂ ↦ coeff m (u q.1) q.2) (p,w) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m = 0
      · subst m
        intro w
        simp only [hZ,hV,hu,Pi.zero_apply,Pi.one_apply]
        exact ⟨ez w,analyticAt_const,analyticAt_const⟩
      have hm₀ : 0 < m := Nat.pos_of_ne_zero hm
      let B (t : P) : Frame :=
        ⟨truncateSeries m (Z t), truncateSeries m (V t), truncateSeries m (u t)⟩
      have hBZ (t : P) : AgreeBelow m (A t).Z (B t).Z := truncateSeries_agree m _
      have hBV (t : P) : AgreeBelow m (A t).V (B t).V := truncateSeries_agree m _
      have hBu (t : P) : AgreeBelow m (A t).u (B t).u := truncateSeries_agree m _
      have hB (t : P) : (B t).Leading (z t) :=
        ⟨(hBZ t 0 hm₀).symm.trans (hZ t), (hBV t 0 hm₀).symm.trans (hV t),
          (hBu t 0 hm₀).symm.trans (hu t)⟩
      have eB : JointAnalyticAt (fun t ↦ (B t).Z) p ∧ JointAnalyticAt (fun t ↦ (B t).V) p ∧
          JointAnalyticAt (fun t ↦ (B t).u) p :=
        ⟨truncateSeries_analytic (fun j hj w ↦ (ih j hj w).1),
          truncateSeries_analytic (fun j hj w ↦ (ih j hj w).2.1),
          truncateSeries_analytic (fun j hj w ↦ (ih j hj w).2.2)⟩
      have hVeq (t : P) : coeff m (s t) - coeff m ((B t).output D.w (L t) (Sum.inl ())) =
          coeff m (V t) := by
        have he := Frame.normal_difference (hBV t) (hBu t) (hA t) (hB t)
        change coeff m ((A t).output D.w (L t) (Sum.inl ())) -
          coeff m ((B t).output D.w (L t) (Sum.inl ())) =
            coeff m (V t) - coeff m (truncateSeries m (V t)) at he
        simpa only [hOutput₀, truncateSeries_top, sub_zero] using he
      have eV (w : ℂ) : AnalyticAt ℂ (fun q : P × ℂ ↦ coeff m (V q.1) q.2) (p,w) :=
        ((es m w).sub (Frame.output_analytic D eB eL (Sum.inl ()) m w)).congr
          (Filter.Eventually.of_forall fun q ↦ congrFun (hVeq q.1) q.2)
      let C (t : P) : Frame := (B t).addAt m 0 (coeff m (V t)) 0
      have hC (t : P) : (C t).Leading (z t) := (B t).addAt_leading (hB t) hm₀ ..
      have hCV (t : P) : coeff m (C t).V = coeff m (V t) := by
        have he := coeff_addAt (B t).V m (coeff m (V t))
        have h₀ : coeff m (B t).V = 0 := truncateSeries_top m _
        exact sub_eq_iff_eq_add.mp he |>.trans (by rw [h₀]; simp)
      have eC : JointAnalyticAt (fun t ↦ (C t).Z) p ∧ JointAnalyticAt (fun t ↦ (C t).V) p ∧
          JointAnalyticAt (fun t ↦ (C t).u) p := by
        simpa only [C,Frame.addAt,map_zero,add_zero] using
          (show JointAnalyticAt (fun t ↦ (B t).Z) p ∧
              JointAnalyticAt (fun t ↦ (B t).V + monomial m (coeff m (V t))) p ∧
              JointAnalyticAt (fun t ↦ (B t).u) p from
            ⟨eB.1, eB.2.1.add (.monomial eV),eB.2.2⟩)
      let δ (i : Fin r) (q : P × ℂ) :=
        coeff m (y q.1 i) q.2 - coeff m ((C q.1).output D.w (L q.1) (Sum.inr i)) q.2
      have eδ (i : Fin r) (w : ℂ) : AnalyticAt ℂ (δ i) (p,w) := by
        exact ((ey i m w).sub (Frame.output_analytic D eC eL (Sum.inr i) m w)).congr
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hδ (q : P × ℂ) (i : Fin r) : δ i q =
          coeff m (u q.1) q.2 * ((D.w i : ℂ) * D.x i (z q.1 q.2)) +
          coeff m (Z q.1) q.2 * deriv (D.x i) (z q.1 q.2) := by
        let t := q.1
        have he := Frame.output_difference D (hL t) hm₀
          ((hBZ t).trans (agree_addAt (B t).Z m 0).symm)
          ((hBV t).trans (agree_addAt (B t).V m (coeff m (V t))).symm)
          ((hBu t).trans (agree_addAt (B t).u m 0).symm) (hA t) (hC t) i q.2
        have hCZ : (C t).Z = (B t).Z := by simp [C,Frame.addAt]
        have hCu : (C t).u = (B t).u := by simp [C,Frame.addAt]
        rw [hOutput, hCZ, hCu, hCV, show coeff m (B t).Z = 0 from truncateSeries_top m _,
          show coeff m (B t).u = 0 from truncateSeries_top m _] at he
        simpa only [δ, A, t, Pi.zero_apply, sub_zero, sub_self, zero_mul, add_zero] using he
      intro w
      obtain ⟨eu,eZ⟩ := tangent_coefficients_analytic D (fun q : P × ℂ ↦ z q.1 q.2)
        (ez w) (fun i ↦ eδ i w) hδ
      exact ⟨eZ,eV w,eu⟩
  exact ⟨fun m w ↦ (hAn m w).1,fun m w ↦ (hAn m w).2.1,fun m w ↦ (hAn m w).2.2⟩

end Family

/-- Every jet solving the homogeneous equations over a lifted generator family has a
unique truncated base, normal and frame coordinate jet. -/
theorem boundary_jets (D : ThetaCone d r k)
    {L : Fin r → Series} (eL : ∀ i, Entire (L i)) (hL : ∀ i, coeff 0 (L i) = D.x i)
    {G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ}
    (hg : ∀ j, (G j).IsWeightedHomogeneous (coneWeights D.w) (D.e j))
    (hg₀ : ∀ j, specializeNormal r (G j) = D.R j)
    (hLG : ∀ j, poleNumeratorEval L (G j) = 0)
    (m : ℕ) (z : ℂ → ℂ) (s : Series) (y : Fin r → Series)
    (hs : coeff 0 s = 0) (hy : ∀ i, coeff 0 (y i) = D.x i ∘ z) :
    let ev := MvPolynomial.eval₂Hom (algebraMap ℂ Series) (Sum.elim (fun _ ↦ s) y)
    let fiber := {p : Series × Series × Series |
      let (Z, V, u) := p
      coeff 0 Z = z ∧ coeff 0 V = 0 ∧ coeff 0 u = 1 ∧
      (∀ l > m, coeff l Z = 0 ∧ coeff l V = 0 ∧ coeff l u = 0) ∧
      EqBelow (m+1) s (u * V) ∧
      ∀ i, EqBelow (m+1) (y i) (u ^ D.w i * Series.pull Z V (L i))}
    fiber.Subsingleton ∧ (fiber.Nonempty ↔ ∀ j, EqBelow (m+1) (ev (G j)) 0) ∧
    ∀ Z V u, (Z, V, u) ∈ fiber → ∀ W,
      let hol := fun F : Series ↦ ∀ j ≤ m, AnalyticOnNhd ℂ (coeff j F) W
      AnalyticOnNhd ℂ z W → hol s → (∀ i, hol (y i)) → hol Z ∧ hol V ∧ hol u := by
  let x : Unit ⊕ Fin r → Series := Sum.elim (fun _ ↦ s) y
  have h₀ : (fun l ↦ coeff 0 (x l)) = Sum.elim (fun _ ↦ 0) (fun i ↦ D.x i ∘ z) := by
    funext l
    cases l with
    | inl l => exact hs
    | inr i => exact hy i
  dsimp only
  let f := {p : Series × Series × Series |
    let (Z, V, u) := p
    coeff 0 Z = z ∧ coeff 0 V = 0 ∧ coeff 0 u = 1 ∧
    (∀ l > m, coeff l Z = 0 ∧ coeff l V = 0 ∧ coeff l u = 0) ∧
    EqBelow (m+1) s (u * V) ∧
    ∀ i, EqBelow (m+1) (y i) (u ^ D.w i * Series.pull Z V (L i))}
  have hF (A : Frame) : (A.Z,A.V,A.u) ∈ f ↔ A.Fits D L m z x := by
    constructor
    · intro ⟨hZ,hV,hu,ht,hs,hy⟩
      refine ⟨⟨hZ,hV,hu⟩, ht, ?_⟩
      rintro (_|i)
      · exact fun j hj ↦ (PowerSeries.jet_eq_jet_iff.mp hs j hj).symm
      · exact fun j hj ↦ (PowerSeries.jet_eq_jet_iff.mp (hy i) j hj).symm
    · intro ⟨hT,ht,he⟩
      exact ⟨hT.1,hT.2.1,hT.2.2,ht,PowerSeries.jet_eq_jet_iff.mpr (he (Sum.inl ())).symm,
        fun i ↦ PowerSeries.jet_eq_jet_iff.mpr (he (Sum.inr i)).symm⟩
  have toRelations {A : Frame} (hA : A.Fits D L m z x) (j : Fin k) :
      AgreeBelow (m+1) (MvPolynomial.aeval x (G j)) 0 := by
    rw [← A.output_compatible D.w eL hA.1.2.1 (hg j) (hLG j)]
    exact polyEval_agree (fun l ↦ (hA.2.2 l).symm) (G j)
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro p hp q hq
    rcases p with ⟨Z,V,u⟩
    rcases q with ⟨Z',V',u'⟩
    exact congrArg (fun A : Frame ↦ (A.Z,A.V,A.u))
      (Frame.fits_unique D hL ((hF ⟨Z,V,u⟩).mp hp) ((hF ⟨Z',V',u'⟩).mp hq))
  · rintro ⟨⟨Z,V,u⟩,h⟩ j
    exact PowerSeries.jet_eq_jet_iff.mpr (toRelations ((hF ⟨Z,V,u⟩).mp h) j)
  · intro h
    obtain ⟨A,hA,_⟩ := Frame.exists_fit D eL hL hg hg₀ hLG h₀ m
      (fun j ↦ PowerSeries.jet_eq_jet_iff.mp (h j))
    exact ⟨(A.Z,A.V,A.u),(hF A).mpr hA⟩
  · intro Z V u h W hz hs hy
    have hA := (hF ⟨Z,V,u⟩).mp h
    obtain ⟨B,hB,hBh⟩ := Frame.exists_fit D eL hL hg hg₀ hLG h₀ m (toRelations hA)
    have he := Frame.fits_unique D hL hB hA
    have hAnalytic (p : ℂ) (hp : p ∈ W) : Frame.Hol p ⟨Z,V,u⟩ := by
      rw [← he]
      apply hBh p (hz p hp)
      rintro (_|i) j hj
      · exact hs j hj p hp
      · exact hy i j hj p hp
    exact ⟨fun j _ p hp ↦ (hAnalytic p hp).1 j,
      fun j _ p hp ↦ (hAnalytic p hp).2.1 j,
      fun j _ p hp ↦ (hAnalytic p hp).2.2 j⟩

end ThetaCone
end FormalNeighborhoods
