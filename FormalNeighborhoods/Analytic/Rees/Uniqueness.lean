module

public import FormalNeighborhoods.Analytic.Rees.Realization
import FormalNeighborhoods.Naturality.Pole.Jet

/-!
# Recovery of walls from a weighted presentation

For a fixed cut and fixed theta generators, the weighted equations of a pole Rees presentation
determine the wall data. This is the uniqueness counterpart to realization of weighted
equations.
-/

public section
noncomputable section

namespace FormalNeighborhoods
open PowerSeries WallConstantTerm

variable {d : Data} {r k : ℕ} {h h' : Walls d} {μ : ℝ}

private theorem ChartMap.coeff_zero_act (A : ChartMap) (F : Series) :
    coeff 0 (A.act F) = coeff 0 F ∘ coeff 0 A.Z :=
  funext fun _ ↦ Series.coeff_zero_pull A.Z (X*A.R) F _

private theorem ChartMap.act_pow' (A : ChartMap) {F : Series} (eF : Entire F) (m : ℕ) :
    A.act (F^m) = A.act F ^ m := by
  induction m with
  | zero => simp [A.act_one]
  | succ m ih => rw [pow_succ,A.act_mul (eF.power m) eF,ih,pow_succ]

private theorem ChartMap.act_of_inverse {A : ChartMap} {U V : Series} (hUV : U*V=1)
    (eU : Entire U) (eV : Entire V) : A.act U * A.act V = 1 := by
  rw [← A.act_mul eU eV,hUV,A.act_one]

private theorem ChartMap.inv_normal_data (A : ChartMap) (f : ℂ → ℂ)
    (hR : coeff 0 A.R = f) (hf : ∀ z, f z ≠ 0) :
    ∃ U : Series, coeff 0 U = 1 ∧ U * A.R = C f := by
  have hNZ : ∀ z, coeff 0 A.R z ≠ 0 := hR ▸ hf
  have hu := Series.isUnit_iff.mpr hNZ
  let R' : Series := ↑hu.unit⁻¹
  have hInv : R' * A.R = 1 := hu.val_inv_mul
  let U := C f * R'
  have hRU : U * A.R = C f := by rw [show U=C f*R' from rfl,mul_assoc,hInv,mul_one]
  refine ⟨U, ?_, hRU⟩
  have hh := congrArg (coeff 0) hRU
  rw [Series.coeff_zero_mul,hR,coeff_zero_C] at hh
  exact funext fun z ↦ mul_right_cancel₀ (hf z) (by simpa using congrFun hh z)

private theorem covariant_compose {A B : ChartMap}
    (eZ : Entire B.Z) (eR : Entire B.R) {L L' L'' : Series}
    (eL : Entire L) (eL' : Entire L') (m : ℕ)
    (hB : B.act L = B.R ^ m * L') (hA : A.act L' = A.R ^ m * L'') :
    (A.compose B).act L = (A.compose B).R ^ m * L'' := by
  rw [ChartMap.compose_act eZ eR eL,hB,A.act_mul (eR.power m) eL',A.act_pow' eR,hA,
    ← mul_assoc,← mul_pow,ChartMap.compose,mul_comm A.R]

private theorem chart_eq_of_covariant {L Y : Fin r → Series} (D : ThetaCone d r k)
    (hL : ∀ i, coeff 0 (L i) = D.x i) {A B : ChartMap}
    (hZ : coeff 0 A.Z = coeff 0 B.Z) {f : ℂ → ℂ}
    (hA : coeff 0 A.R = f) (hB : coeff 0 B.R = f) (hf : ∀ z, f z ≠ 0)
    (hYA : ∀ i, A.act (L i) = A.R ^ D.w i * Y i)
    (hYB : ∀ i, B.act (L i) = B.R ^ D.w i * Y i) : A = B := by
  obtain ⟨u,hu,huA⟩ := A.inv_normal_data f hA hf
  obtain ⟨v,hv,hvB⟩ := B.inv_normal_data f hB hf
  have hs : u * (X*A.R) = v * (X*B.R) := by
    rw [mul_left_comm u X, mul_left_comm v X,huA,hvB]
  have hh (i : Fin r) :
      u ^ D.w i * Series.pull A.Z (X*A.R) (L i) =
        v ^ D.w i * Series.pull B.Z (X*B.R) (L i) := by
    change u ^ D.w i * A.act (L i) = v ^ D.w i * B.act (L i)
    rw [hYA,hYB,← mul_assoc,← mul_assoc,← mul_pow,← mul_pow,huA,hvB]
  obtain ⟨hzz,hVV,_⟩ := D.formal_boundary_coordinates_unique hL hZ
    (coeff_zero_X_mul _) (coeff_zero_X_mul _) hu hv hs hh
  have hr := X_mul_injective hVV
  cases A
  cases B
  congr

private theorem exists_coordinate_transition (D : ThetaCone d r k)
    {L Y : Fin r → Series} (hL : ∀ i, coeff 0 (L i) = D.x i) (hY : ∀ i, coeff 0 (Y i) = D.x i)
    (eL : ∀ i, Entire (L i)) (eY : ∀ i, Entire (Y i))
    (pL : ∀ i, PeriodicSeries (L i)) (pY : ∀ i, PeriodicSeries (Y i))
    (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ)
    (hg : ∀ j, (G j).IsWeightedHomogeneous (coneWeights D.w) (D.e j))
    (hg₀ : ∀ j, ThetaCone.specializeNormal r (G j) = D.R j)
    (hLG : ∀ j, poleNumeratorEval L (G j) = 0)
    (hYG : ∀ j, poleNumeratorEval Y (G j) = 0) :
    ∃ T : ChartMap, (Entire T.Z ∧ Entire T.R ∧ PeriodicSeries (T.Z-Series.base) ∧ PeriodicSeries T.R) ∧
      coeff 0 T.Z = id ∧ coeff 0 T.R = 1 ∧ ∀ i, T.act (L i) = T.R ^ D.w i * Y i := by
  obtain ⟨Z,V,u,⟨hZ,hV,hu,hs,hy⟩,hE⟩ := D.exists_formal_boundary_coordinates eL hL hg hg₀ hLG
    id X Y (coeff_zero_X) hY hYG
  have hE' (p : ℂ) := hE p analyticAt_id (fun j ↦ Entire.X j p) (fun i j ↦ eY i j p)
  have hPer := periodic_formal_coordinates D hL pL (τ := 0)
    (funext fun z ↦ by simpa only [id_eq,add_zero] using congrFun hZ z)
    hV hu (hs ▸ PeriodicSeries.X) (fun i ↦ hy i ▸ pY i)
  let T : ChartMap := ⟨Z,Series.tail V⟩
  have hv : V = X*T.R := (x_mul_tail_of_zero hV).symm
  have huT : u*T.R=1 := by
    apply X_mul_injective
    change X*(u*T.R) = X*1
    rw [← mul_assoc,mul_comm X u,mul_assoc,← hv,← hs,mul_one]
  have hR : coeff 0 T.R = 1 := by
    have hh := congrArg (coeff 0) huT
    simpa only [Series.coeff_zero_mul,hu,one_mul,coeff_zero_one] using hh
  have hU : IsUnit u := Series.isUnit_iff.mpr fun z ↦ hu ▸ one_ne_zero
  refine ⟨T,⟨fun j z ↦ (hE' z).1 j,?_,hPer.1,?_⟩,hZ,hR,?_⟩
  · intro j z
    rw [show T.R = Series.tail V from rfl,Series.tail,coeff_mk]
    exact (hE' z).2.1 (j+1)
  · intro j z
    rw [show T.R = Series.tail V from rfl,Series.tail,coeff_mk]
    exact hPer.2.1 (j+1) z
  · intro i
    apply (hU.pow (D.w i)).mul_left_cancel
    rw [← mul_assoc,← mul_pow,huT,one_pow,one_mul]
    change u ^ D.w i * Series.pull Z (X * T.R) (L i) = Y i
    rw [← hv,← hy i]

private theorem unique_walls_of_conjugacy
    {T : ChartMap} (eZ : Entire T.Z) (eR : Entire T.R)
    (pZ : PeriodicSeries (T.Z - Series.base)) (pR : PeriodicSeries T.R)
    (hZ : coeff 0 T.Z = id) (hR : coeff 0 T.R = 1)
    (hT : (standardChart h' μ).compose T = T.compose (standardChart h μ)) : h' = h := by
  let S := standardChart h' μ
  let A := standardChart h μ
  have hS := standardChart_regular h' μ
  have hA := standardChart_regular h μ
  have hS₀ := standardChart_leading h' μ
  have hA₀ := standardChart_leading h μ
  have hSJ : S.logJac = S.R := standardChart_logJac h' μ
  have hAJ : A.logJac = A.R := standardChart_logJac h μ
  have hJ : S.act T.logJac * S.R = T.act A.R * T.logJac := by
    have he := congrArg ChartMap.logJac hT
    rwa [ChartMap.compose_logJac hS.1 hS.2.1 eZ eR,
      ChartMap.compose_logJac eZ eR hA.1 hA.2.1,hSJ,hAJ] at he
  have hC : S.R * S.act T.R = T.R * T.act A.R := congrArg ChartMap.R hT
  have hTR : IsUnit T.R := Series.isUnit_iff.mpr fun z ↦ hR ▸ one_ne_zero
  let V : Series := ↑hTR.unit⁻¹
  have hVR : T.R * V = 1 := hTR.mul_val_inv
  obtain ⟨eV,pV⟩ := entire_periodic_inv hTR eR pR
  let U := T.logJac * V
  have eJ : Entire T.logJac :=
    ((eR.add eR.euler).mul eZ.dz).sub (eR.dz.mul eZ.euler)
  have hBaseZ : dz Series.base = 1 := Series.Axis.horizontal_base
  have pD : PeriodicSeries (dz T.Z) := by
    rw [show dz T.Z = dz (T.Z-Series.base) + 1 from by
      rw [← hBaseZ]
      ext j z
      simp only [coeff_dz,map_add,map_sub,Pi.add_apply]
      rw [deriv_sub (eZ j z).differentiableAt (Entire.base j z).differentiableAt]
      ring]
    intro j z
    simp only [map_add,Pi.add_apply,pZ.dz j z,coeff_one]
    split_ifs <;> rfl
  have pE : PeriodicSeries (euler T.Z) := by
    rw [show euler T.Z = euler (T.Z-Series.base) by
      ext j z
      simp only [coeff_euler,map_sub, Pi.mul_apply,Pi.sub_apply,Series.base,coeff_C]
      split_ifs with hj
      · subst j; simp
      · simp]
    exact pZ.euler
  have pJ : PeriodicSeries T.logJac :=
    ((by
      intro j z
      simp only [map_add,Pi.add_apply, pR j z, pR.euler j z] :
      PeriodicSeries (T.R + euler T.R)).mul pD).sub (pR.dz.mul pE)
  have eU : Entire U := eJ.mul eV
  have pU : PeriodicSeries U := pJ.mul pV
  have hU : T.R * U = T.logJac := by rw [show U=T.logJac*V from rfl, mul_left_comm T.R T.logJac, hVR, mul_one]
  have hUA : S.act U = U := by
    have hUnit : IsUnit S.R := Series.isUnit_iff.mpr fun z ↦ hS₀.2 ▸ d.factor_nonzero (0,1) z
    have hUnit' : IsUnit (S.act T.R) := isUnit_iff_exists_inv.mpr
      ⟨S.act V,ChartMap.act_of_inverse hVR eR eV⟩
    apply (hUnit.mul hUnit').mul_left_cancel
    calc
      S.R * S.act T.R * S.act U = S.act T.logJac * S.R := by
        rw [mul_assoc, ← S.act_mul eR eU,hU,mul_comm]
      _ = T.act A.R * T.logJac := hJ
      _ = S.R * S.act T.R * U := by rw [hC,mul_comm T.R, mul_assoc,hU]
  have hz₀ : coeff 0 U = 1 := by
    have hh := congrArg (coeff 0) hU
    rw [Series.coeff_zero_mul,hR,one_mul] at hh
    rw [hh,ChartMap.logJac,map_sub,Series.coeff_zero_mul,Series.coeff_zero_mul,map_add,coeff_euler,coeff_euler,
      Nat.cast_zero,zero_mul,zero_mul,add_zero,mul_zero,sub_zero,hR,one_mul,coeff_dz,hZ,deriv_id']
    rfl
  have huPole : IsPoleNumerator h' μ 0 U :=
    isPoleNumerator_of_act_eq _ _ _ _ eU pU (by simpa only [pow_zero,one_mul] using hUA)
  have hOnePole : IsPoleNumerator h' μ 0 (1 : Series) :=
    isPoleNumerator_of_act_eq _ _ _ _ (JointAnalyticAt.one (0 : ℂ)).entire
      (by intro j z; rw [coeff_one]; split_ifs <;> rfl) (by rw [pow_zero,one_mul]; exact S.act_one)
  have hue : U = 1 := sub_eq_zero.mp ((huPole.sub hOnePole).zero_of_weight_zero
    (by rw [map_sub,hz₀,coeff_zero_one,sub_self]))
  have hTj : T.logJac = 1 * T.R := by rw [← hU,hue,mul_one,one_mul]
  let I : ChartMap := ⟨Series.base,1⟩
  have hId (F : Series) : I.act F = F := by
    apply PowerSeries.ext
    intro j
    funext z
    change coeff j (Series.pull (C id) (X*1) F) z = _
    rw [mul_one,Series.coeff_pull_C,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_self _))]
    · simp
    · intro l _ hl
      simp [coeff_X_pow,Ne.symm hl]
  have hI (m : ℕ) : WallStage S 1 1 h' μ m I := by
    refine ⟨Entire.base,(JointAnalyticAt.one (0 : ℂ)).entire,?_,?_,coeff_zero_C id,coeff_zero_one,?_,?_⟩
    · intro j z
      change coeff j (Series.base-Series.base) (z+1) = _
      rw [sub_self,map_zero]
      rfl
    · intro j z
      change coeff j (1 : Series) (z+1) = _
      rw [coeff_one]
      split_ifs <;> rfl
    · change (1 + euler 1) * dz Series.base - dz 1 * euler Series.base = 1 * 1
      rw [hBaseZ]
      simp [euler,Series.base]
    · intro j _
      rw [hId]
      exact congrArg (coeff j) S.act_base
  have hStage (m : ℕ) : WallStage S 1 1 h μ m T :=
    ⟨eZ,eR,pZ,pR,hZ,hR,hTj,fun j _ ↦ congrArg (coeff j) (congrArg ChartMap.Z hT)⟩
  have hMark (z : ℂ) : coeff 0 S.R z * (1 : ℂ → ℂ) (z+d.τ) =
      d.factor (0,1) z * (1 : ℂ → ℂ) z := by rw [hS₀.2]; rfl
  exact funext fun m ↦ (WallStage.unique (coeff_zero_one (R := ℂ → ℂ))
    hS₀.1 hMark (fun _ ↦ one_ne_zero) (hI (m+1)) (hStage (m+1))).1 m (Nat.lt_succ_self _)

/-- Two pole Rees presentations with the same specialized theta cone, equations and cut have
identical walls. -/
theorem PoleReesPresentation.wall_unique (D : ThetaCone d r k)
    (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ)
    (hg : ∀ j, (G j).IsWeightedHomogeneous (coneWeights D.w) (D.e j))
    (hg₀ : ∀ j, ThetaCone.specializeNormal r (G j) = D.R j)
    (P : PoleReesPresentation h μ D.w D.x G)
    (Q : PoleReesPresentation h' μ D.w D.x G) : h = h' := by
  have hLG (j : Fin k) := (P.kernel_eq (D.e j) _ (hg j)).mpr (Ideal.subset_span (Set.mem_range_self j))
  have hYG (j : Fin k) := (Q.kernel_eq (D.e j) _ (hg j)).mpr (Ideal.subset_span (Set.mem_range_self j))
  have eL (i : Fin r) := (P.lift_spec i).2.1
  have eY (i : Fin r) := (Q.lift_spec i).2.1
  obtain ⟨T,⟨eZ,eR,pZ,pR⟩,hZ,hR,hT⟩ := exists_coordinate_transition D
    (fun i ↦ (P.lift_spec i).1) (fun i ↦ (Q.lift_spec i).1) eL eY
    (fun i ↦ (P.lift_spec i).2.2.1) (fun i ↦ (Q.lift_spec i).2.2.1) G hg hg₀ hLG hYG
  let S := standardChart h' μ
  let A := standardChart h μ
  have hS := standardChart_regular h' μ
  have hA := standardChart_regular h μ
  have hS₀ := standardChart_leading h' μ
  have hA₀ := standardChart_leading h μ
  have hc : S.compose T = T.compose A := by
    apply chart_eq_of_covariant D (fun i ↦ (P.lift_spec i).1) (f := d.factor (0,1))
      (Y := Q.lifts)
    · change coeff 0 (S.act T.Z) = coeff 0 (T.act A.Z)
      rw [ChartMap.coeff_zero_act,ChartMap.coeff_zero_act,hZ,Function.id_comp,Function.comp_id]
      exact hS₀.1.trans hA₀.1.symm
    · change coeff 0 (S.R * S.act T.R) = _
      rw [Series.coeff_zero_mul,ChartMap.coeff_zero_act,hR,hS₀.2]
      simp
    · change coeff 0 (T.R * T.act A.R) = _
      rw [Series.coeff_zero_mul,ChartMap.coeff_zero_act,hR,hA₀.2,hZ,Function.comp_id,one_mul]
    · exact d.factor_nonzero (0,1)
    · intro i
      exact covariant_compose eZ eR (eL i) (eY i) _ (hT i) (Q.lift_spec i).2.act_eq
    · intro i
      exact covariant_compose hA.1 hA.2.1 (eL i) (eL i) _ (P.lift_spec i).2.act_eq (hT i)
  exact (unique_walls_of_conjugacy eZ eR pZ pR hZ hR hc).symm

end FormalNeighborhoods
