module

public import EllipticNeighborhoods.Walls.Cut
public import EllipticNeighborhoods.Walls.Truncation
public import EllipticNeighborhoods.Walls.StepForm
public import EllipticNeighborhoods.Geometry.CoverComparison

/-! The compatible formal coordinate changes obtained by moving a wall cut. -/
public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series
open scoped Topology

def wallProductAlgHom {d : Data} (h : Walls d) : List ℚ → entireSeries →ₐ[ℂ] entireSeries
  | [] => AlgHom.id ℂ _
  | s :: ss => (wallAlgHom h s).comp (wallProductAlgHom h ss)

theorem wallProductAlgHom_apply {d : Data} (h : Walls d) (ss : List ℚ) (F : entireSeries) :
    (wallProductAlgHom h ss F).val = wallProduct h ss F.val := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change wallFlow h s (wallProductAlgHom h ss F).val = wallFlow h s (wallProduct h ss F.val)
    rw [ih]

theorem wallProduct_zero (d : Data) (h : Walls d) (ss : List ℚ) (F : Series) :
    coeff 0 (wallProduct h ss F) = coeff 0 F := by
  funext z
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change coeff 0 (wallFlow h s (wallProduct h ss F)) z = _
    simpa [wallFlow] using ih

theorem wallProduct_first_normal {d : Data} (h : Walls d) (ss : List ℚ) :
    coeff 1 (wallProduct h ss X) = 1 := by
  induction ss with
  | nil => exact coeff_one_X
  | cons s ss ih =>
    change coeff 1 (wallFlow h s (wallProduct h ss X)) = _
    have h₀ : EqBelow 1 (wallProduct h ss X) 0 :=
      (eqBelow_one_iff _ _).mpr (by rw [wallProduct_zero d, coeff_zero_X, map_zero])
    rw [wallFlow_eq_flow, flow_identity_below Nat.one_pos (wall_positive h s) h₀ 1 (by decide), ih]

private theorem wallProduct_const {d : Data} (h : Walls d) (ss : List ℚ) (a : ℂ) :
    wallProduct h ss (C (fun _ ↦ a)) = C (fun _ ↦ a) := by
  have he := congrArg Subtype.val ((wallProductAlgHom h ss).commutes a)
  rw [wallProductAlgHom_apply, Subalgebra.coe_algebraMap, PowerSeries.algebraMap_apply] at he
  exact he

private theorem wallProduct_bracket {d : Data} (h : Walls d) (ss : List ℚ) {F G : Series}
    (hF : Entire F) (hG : Entire G) :
    wallProduct h ss (bracket F G) = bracket (wallProduct h ss F) (wallProduct h ss G) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change wallFlow h s (wallProduct h ss (bracket F G)) =
      bracket (wallFlow h s (wallProduct h ss F)) (wallFlow h s (wallProduct h ss G))
    rw [ih, wallFlow_poisson h s (entire_wallProduct h ss hF) (entire_wallProduct h ss hG)]

private theorem wallProduct_logJac {d : Data} (h : Walls d) (ss : List ℚ) :
    X * jacobian (wallProduct h ss base) (wallProduct h ss X) = wallProduct h ss X := by
  let c := C (fun _ : ℂ ↦ kappa⁻¹)
  have hb : bracket X base = c * X := by
    have hz : dz base = 1 := Axis.horizontal_base
    rw [bracket_jacobian, jacobian, derivative_X, hz, base, derivative_C]
    simp [c]
  have hc : wallProduct h ss (c * X) = c * wallProduct h ss X := by
    let c' := algebraMap ℂ entireSeries (kappa⁻¹)
    have hc' : c'.val = c := by simp [c', c, PowerSeries.algebraMap_apply]; rfl
    have hmul := congrArg Subtype.val (map_mul (wallProductAlgHom h ss) c' entireNormal)
    rw [Subalgebra.coe_mul, wallProductAlgHom_apply, wallProductAlgHom_apply, wallProductAlgHom_apply,
      Subalgebra.coe_mul, hc', wallProduct_const h ss] at hmul
    exact hmul
  have he := wallProduct_bracket h ss entire_X entire_base
  rw [hb, hc, bracket_jacobian] at he
  have hu : IsUnit c :=
    (isUnit_iff_exists_inv.mpr ⟨fun _ : ℂ ↦ kappa, funext fun _ ↦ inv_mul_cancel₀ kappa_ne_zero⟩).map C
  exact hu.mul_right_inj.mp he.symm

theorem wallProduct_substitution {d : Data} (h : Walls d) (ss : List ℚ) {F : Series}
    (hF : Entire F) :
    wallProduct h ss F = pull (wallProduct h ss base) (wallProduct h ss X) F := by
  have hz : coeff 0 (wallProductAlgHom h ss entireNormal).val = 0 := by
    rw [wallProductAlgHom_apply, show entireNormal.val = (X : Series) by rfl, wallProduct_zero d,
      coeff_zero_X]
  simpa only [wallProductAlgHom_apply, entireNormal, entireBase] using
    entireAlgHom_substitution (wallProductAlgHom h ss) hz ⟨F, hF⟩

private theorem wallProduct_int_commutes {d : Data} (h : Walls d) (ss : List ℚ) (a : ℤ)
    (F : Series) : deckPull d (a, 0) (wallProduct h ss F) =
      wallProduct h ss (deckPull d (a, 0) F) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change deckPull d (a, 0) (wallFlow h s (wallProduct h ss F)) =
      wallFlow h s (wallProduct h ss (deckPull d (a, 0) F))
    rw [deckPull_int_wallFlow, ih]

private theorem wallProduct_int_base {d : Data} (h : Walls d) (ss : List ℚ) (a : ℤ) :
    deckPull d (a, 0) (wallProduct h ss base) = wallProduct h ss base + C (fun _ ↦ (a : ℂ)) := by
  rw [wallProduct_int_commutes, deckPull_int_base]
  let α := algebraMap ℂ entireSeries (a : ℂ)
  have ha : α.val = C (fun _ ↦ (a : ℂ)) := by
    change (algebraMap ℂ entireSeries (a : ℂ)).val = _
    rw [Subalgebra.coe_algebraMap, PowerSeries.algebraMap_apply]
    rfl
  have he := congrArg Subtype.val (map_add (wallProductAlgHom h ss) entireBase α)
  rw [Subalgebra.coe_add, wallProductAlgHom_apply, wallProductAlgHom_apply, wallProductAlgHom_apply,
    Subalgebra.coe_add, ha, wallProduct_const h ss] at he
  exact he

private theorem wallProduct_int_X {d : Data} (h : Walls d) (ss : List ℚ) (a : ℤ) :
    deckPull d (a, 0) (wallProduct h ss X) = wallProduct h ss X := by
  have hx : deckPull d (a, 0) (X : Series) = X := by
    ext m z
    rw [coeff_deckPull_int, coeff_X]
    split <;> rfl
  rw [wallProduct_int_commutes, hx]

theorem wallProduct_compatible {d : Data} {μ ν : ℝ} (h : Walls d) {m M N : ℕ}
    {ss tt : List ℚ} (hs : ss.Pairwise (· < ·)) (ht : tt.Pairwise (· < ·))
    (hss : ∀ s : ℚ, s ∈ ss ↔ μ < (s : ℝ) ∧ (s : ℝ) ≤ ν ∧ hitsDegree M s)
    (htt : ∀ s : ℚ, s ∈ tt ↔ μ < (s : ℝ) ∧ (s : ℝ) ≤ ν ∧ hitsDegree N s)
    (hM : m ≤ M + 1) (hN : m ≤ N + 1) (F : Series) :
    EqBelow m (wallProduct h ss F) (wallProduct h tt F) := by
  unfold wallProduct
  apply foldr_wallFlow_eqBelow_of_active_mem h hs ht _ F
  intro s ha
  rw [hss, htt]
  obtain ⟨k, hk, hkm, p, hp⟩ := ha
  exact ⟨fun h ↦ ⟨h.1, h.2.1, k, hk, by omega, p, hp⟩,
    fun h ↦ ⟨h.1, h.2.1, k, hk, by omega, p, hp⟩⟩

structure CutTower {d : Data} (h : Walls d) (μ ν : ℝ) where
  crossed : ℕ → List ℚ
  sorted : ∀ n : ℕ, (crossed n).Pairwise (· < ·)
  mem : ∀ n s, s ∈ crossed n ↔ μ < (s : ℝ) ∧ (s : ℝ) ≤ ν ∧ hitsDegree n s

@[expose] def CutTower.image {d : Data} {h : Walls d} {μ ν : ℝ} (D : CutTower h μ ν)
    (F : Series) : Series := assemble fun n ↦ wallProduct h (D.crossed n) F

theorem CutTower.image_spec {d : Data} {h : Walls d} {μ ν : ℝ} (D : CutTower h μ ν)
    (F : Series) (n : ℕ) : EqBelow (n + 1) (D.image F) (wallProduct h (D.crossed n) F) := by
  have he (k : ℕ) : EqBelow (k + 1) (wallProduct h (D.crossed (k + 1)) F)
      (wallProduct h (D.crossed k) F) :=
    wallProduct_compatible h (D.sorted (k + 1)) (D.sorted k) (D.mem (k + 1)) (D.mem k)
      (by omega) le_rfl F
  exact (assemble_spec _ (fun k ↦ (he k).mono (by omega)) _).trans (he n)

theorem CutTower.entire_image {d : Data} {h : Walls d} {μ ν : ℝ} (D : CutTower h μ ν)
    {F : Series} (hF : Entire F) : Entire (D.image F) := by
  intro j z
  rw [D.image_spec F j j (Nat.lt_succ_self j)]
  exact entire_wallProduct h _ hF j z

theorem CutTower.image_zero {d : Data} {h : Walls d} {μ ν : ℝ} (D : CutTower h μ ν)
    (F : Series) : coeff 0 (D.image F) = coeff 0 F := by
  rw [D.image_spec F 0 0 Nat.zero_lt_one, wallProduct_zero d]

private theorem CutTower.image_normal_one {d : Data} {h : Walls d} {μ ν : ℝ} (D : CutTower h μ ν) :
    coeff 1 (D.image X) = 1 := by
  rw [D.image_spec X 1 1 (by decide), wallProduct_first_normal]

private theorem x_mul_jacobian (P Q : Series) :
    X * jacobian P Q = dz P * euler Q - euler P * dz Q := by
  unfold jacobian euler
  ring

private theorem CutTower.image_logJac {d : Data} {h : Walls d} {μ ν : ℝ} (D : CutTower h μ ν) :
    X * jacobian (D.image base) (D.image X) = D.image X := by
  apply PowerSeries.ext
  intro j
  let Z := wallProduct h (D.crossed j) base
  let V := wallProduct h (D.crossed j) X
  have hz : EqBelow (j + 1) (D.image base) Z := D.image_spec base j
  have hv : EqBelow (j + 1) (D.image X) V := D.image_spec X j
  have hj := congrArg (coeff j) (wallProduct_logJac h (D.crossed j))
  rw [x_mul_jacobian, map_sub, hz.dz.mul hv.euler j (Nat.lt_succ_self j),
    hz.euler.mul hv.dz j (Nat.lt_succ_self j), hv j (Nat.lt_succ_self j)]
  simpa only [x_mul_jacobian, map_sub, Z, V] using hj

private theorem CutTower.image_base_translate {d : Data} {h : Walls d} {μ ν : ℝ}
    (D : CutTower h μ ν) (a : ℤ) :
    deckPull d (a, 0) (D.image base) = D.image base + C (fun _ ↦ (a : ℂ)) := by
  apply PowerSeries.ext
  intro j
  have hz := D.image_spec base j
  rw [hz.deckPull d (a, 0) j (Nat.lt_succ_self j), ((hz.add (EqBelow.refl _)) j (Nat.lt_succ_self j))]
  exact congrArg (coeff j) (wallProduct_int_base h (D.crossed j) a)

private theorem CutTower.image_normal_translate {d : Data} {h : Walls d} {μ ν : ℝ}
    (D : CutTower h μ ν) (a : ℤ) :
    deckPull d (a, 0) (D.image X) = D.image X := by
  apply PowerSeries.ext
  intro j
  have hv := D.image_spec X j
  rw [hv.deckPull d (a, 0) j (Nat.lt_succ_self j), hv j (Nat.lt_succ_self j)]
  exact congrArg (coeff j) (wallProduct_int_X h (D.crossed j) a)

theorem normal_tail_eq {V : Series} (hV : coeff 0 V = 0) : X * tail V = V := by
  apply PowerSeries.ext
  intro j
  cases j with
  | zero => simp [hV]
  | succ j =>
    have h := coeff_X_pow_mul (tail V) 1 j
    rw [pow_one, coeff_tail] at h
    exact h

@[expose] def cutChart {d : Data} {h : Walls d} {μ ν : ℝ} (D : CutTower h μ ν)
    (B : ChartMap) : ChartMap :=
  ⟨B.act (D.image base), tail (B.act (D.image X))⟩

theorem cutChart_normal {d : Data} {h : Walls d} {μ ν : ℝ} (D : CutTower h μ ν)
    (B : ChartMap) : X * (cutChart D B).R = B.act (D.image X) := by
  change X * tail (B.act (D.image X)) = _
  apply normal_tail_eq
  funext z
  rw [ChartMap.act, coeff_zero_pull, D.image_zero]
  simp

private theorem CutTower.adapted {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S}
    {h : Walls d} {μ ν : ℝ} (D : CutTower h μ ν) {B : g.Chart → ChartMap}
    (b : Adapted g Ω B) : Adapted g Ω (fun i ↦ cutChart D (B i)) := by
  intro i
  have hP := D.entire_image entire_base
  have hQ := D.entire_image entire_X
  have hZ (j : ℕ) (z : ℂ) (hz : z ∈ i.U) : AnalyticAt ℂ (coeff j ((B i).act (D.image base))) z :=
    analytic_coeff_pull (b.analytic_Z i hz) (b.analytic_T i hz) (fun k ↦ hP k _) j
  have hV (j : ℕ) (z : ℂ) (hz : z ∈ i.U) : AnalyticAt ℂ (coeff j ((B i).act (D.image X))) z :=
    analytic_coeff_pull (b.analytic_Z i hz) (b.analytic_T i hz) (fun k ↦ hQ k _) j
  refine ⟨fun j z hz ↦ (hZ j z hz).differentiableAt.differentiableWithinAt, fun j z hz ↦ ?_,
    fun z hz ↦ ?_, fun z hz j ↦ ?_⟩
  · change DifferentiableWithinAt ℂ (coeff j (tail ((B i).act (D.image X)))) i.U z
    rw [coeff_tail]
    exact (hV (j + 1) z hz).differentiableAt.differentiableWithinAt
  · change coeff 0 ((B i).act (D.image base)) z = z ∧
      coeff 0 (tail ((B i).act (D.image X))) z * TauCeti.holomorphicGerms.eval z hz (g.c i) = 1
    constructor
    · rw [ChartMap.act, coeff_zero_pull, D.image_zero, b.Z0 i hz]
      simp [base]
    · rw [coeff_tail, ChartMap.act, coeff_pull_of_vanish (by simp), D.image_normal_one,
        Pi.one_apply, pow_one, one_mul, b.T1 i hz, ← conormal_eq g i hz,
        inv_mul_cancel₀ (conormal_ne g i hz)]
      intro k hk
      obtain rfl : k = 0 := by omega
      rw [D.image_zero, coeff_zero_X]
  · have hJ : X * jacobian (D.image base) (D.image X) = D.image X * 1 := by
      rw [D.image_logJac, mul_one]
    have hL : LogPair 1 (D.image base) (D.image X) (coeff 0 (B i).Z z) := by
      exact ⟨.of_forall fun _ ↦ by rw [D.image_zero, coeff_zero_X], fun k ↦ by rw [hJ]⟩
    have hh := hL.compose (b.analytic_Z i hz) (b.analytic_T i hz) (by simp)
      (by rw [b.T1 i hz]; exact inv_ne_zero (conormal_ne g i hz))
      (fun k ↦ hP k _) (fun k ↦ hQ k _) (coeffsAnalytic _).one_mem
      (fun k ↦ (congrArg (coeff k) hJ).eventuallyEq)
      (by rw [pull_one, mul_one]; exact (b.logPair i hz).2)
    have hj := hh.defect_tail j
    rw [defect, jacobian_X, map_sub, Pi.sub_apply, map_zero, Pi.zero_apply, sub_eq_zero] at hj
    exact hj

private theorem chart_act_comp {B : ChartMap} {P Q F : Series}
    (hP : Entire P) (hQ : Entire Q) (hF : Entire F) (hQ₀ : coeff 0 Q = 0) :
    B.act (pull P Q F) = pull (B.act P) (B.act Q) F := by
  ext m z
  have h₀ : coeff 0 ((X : Series) * B.R) z = 0 := by simp
  exact pull_comp_at (Z := P) (V := Q) (Z' := B.Z) (V' := X * B.R)
    (fun j ↦ hP j _) (fun j ↦ hQ j _) (hQ₀ ▸ EventuallyEq.rfl) h₀ (fun j ↦ hF j _) m

theorem CutTower.cutChart_act {d : Data} {h : Walls d} {μ ν : ℝ} (D : CutTower h μ ν)
    (B : ChartMap) {F : Series} (hF : Entire F) :
    (cutChart D B).act F = B.act (pull (D.image base) (D.image X) F) := by
  rw [ChartMap.act, cutChart_normal]
  change pull (B.act (D.image base)) (B.act (D.image X)) F = _
  exact (chart_act_comp (D.entire_image entire_base) (D.entire_image entire_X) hF
    (by rw [D.image_zero, coeff_zero_X])).symm

theorem CutTower.pull_approx {d : Data} {h : Walls d} {μ ν : ℝ} (D : CutTower h μ ν)
    (n : ℕ) {F : Series} (hF : Entire F) :
    EqBelow (n + 1) (pull (D.image base) (D.image X) F) (wallProduct h (D.crossed n) F) := by
  intro j hj
  funext z
  rw [wallProduct_substitution h _ hF]
  exact AgreeBelow.pull (Nat.succ_pos n)
    (fun k hk ↦ congrFun (D.image_spec base n k hk) z)
    (fun k hk ↦ congrFun (D.image_spec X n k hk) z) F j hj

private theorem CutTower.cutChart_frame {d : Data} {h : Walls d} {μ ν : ℝ} (D : CutTower h μ ν)
    (B : ChartMap) :
    (cutChart D B).Z = B.act (D.image base) ∧ X * (cutChart D B).R = B.act (D.image X) :=
  ⟨rfl, cutChart_normal D B⟩

private def deckIntAlgHom (d : Data) (a : ℤ) : entireSeries →ₐ[ℂ] entireSeries where
  toFun F := ⟨deckPull d (a, 0) F.val, fun j z ↦ by
    have h := funext (coeff_deckPull_int d a F.val j)
    rw [h]
    exact (F.property j (z + a)).comp (f := fun w ↦ w + (a : ℂ))
      (analyticAt_id.fun_add analyticAt_const)⟩
  map_zero' := Subtype.ext (deckPull_zero d _)
  map_one' := Subtype.ext (by
    change deckPull d (a, 0) 1 = 1
    have h : (C (fun _ : ℂ ↦ (1 : ℂ)) : Series) = 1 := map_one C
    exact h ▸ deckPull_C_const d (a, 0) 1)
  map_add' F G := Subtype.ext (deckPull_add d _ _ _)
  map_mul' F G := Subtype.ext (deck_mul d _ _ _)
  commutes' c := Subtype.ext (by
    change deckPull d (a, 0) (algebraMap ℂ Series c) = algebraMap ℂ Series c
    rw [PowerSeries.algebraMap_apply]
    exact deckPull_C_const d (a, 0) c)

private theorem deckIntAlgHom_apply (d : Data) (a : ℤ) (F : entireSeries) :
    (deckIntAlgHom d a F).val = deckPull d (a, 0) F.val := rfl

private theorem deckInt_X (d : Data) (a : ℤ) :
    deckPull d (a, 0) (X : Series) = X := by
  ext m z
  rw [coeff_deckPull_int, coeff_X]
  split <;> rfl

private theorem transfer_act_of_coords {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S}
    {B : g.Chart → ChartMap} (b : Adapted g Ω B) {i j : g.Chart} {z w : ℂ}
    (e : Overlap i j z w) {M : ℕ} (T : entireSeries →ₐ[ℂ] entireSeries)
    (hT₀ : coeff 0 (T entireNormal).val = 0)
    (hZ : agreesThrough M z (i.transfer j (B j).Z) ((B i).act (T entireBase).val))
    (hV : agreesThrough M z (i.transfer j (X * (B j).R)) ((B i).act (T entireNormal).val))
    (F : entireSeries) :
    agreesThrough M z (i.transfer j ((B j).act F.val)) ((B i).act (T F).val) := by
  have hl : sameAt z (i.transfer j ((B j).act F.val))
      (pull (i.transfer j (B j).Z) (i.transfer j (X * (B j).R)) F.val) := by
    apply pull_comp_at
    · change ∀ k, AnalyticAt ℂ (coeff k (B j).Z) (coeff 0 (i.transZ j) z)
      rw [e.Z0]
      exact b.analytic_Z j e.right
    · change ∀ k, AnalyticAt ℂ (coeff k (X * (B j).R)) (coeff 0 (i.transZ j) z)
      rw [e.Z0]
      exact b.analytic_T j e.right
    · exact .of_forall fun _ ↦ by simp
    · exact e.T0.eq_of_nhds
    · exact fun k ↦ F.property k _
  have hr : (B i).act (T F).val =
      pull ((B i).act (T entireBase).val) ((B i).act (T entireNormal).val) F.val := by
    rw [entireAlgHom_substitution T hT₀ F]
    exact chart_act_comp (T entireBase).property (T entireNormal).property F.property hT₀
  intro k hk
  rw [hl k, hr]
  exact AgreeBelow.pull (Nat.succ_pos M)
    (fun j hj ↦ hZ j (Nat.lt_succ_iff.mp hj)) (fun j hj ↦ hV j (Nat.lt_succ_iff.mp hj)) F.val
    k (Nat.lt_succ_iff.mpr hk)

private theorem cutChart_transfer {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S}
    {h : Walls d} {μ ν : ℝ} (D : CutTower h μ ν)
    {B : g.Chart → ChartMap} (b : Adapted g Ω B) {i j : g.Chart} {z w : ℂ}
    (e : Overlap i j z w) {M : ℕ} (T T' : entireSeries →ₐ[ℂ] entireSeries)
    (hT₀ : coeff 0 (T entireNormal).val = 0)
    (hZ : agreesThrough M z (i.transfer j (B j).Z) ((B i).act (T entireBase).val))
    (hV : agreesThrough M z (i.transfer j (X * (B j).R)) ((B i).act (T entireNormal).val))
    (hT : ∀ A B : entireSeries, EqBelow (M + 1) A.val B.val →
      EqBelow (M + 1) (T A).val (T B).val)
    (hInter : ∀ F : entireSeries, wallProduct h (D.crossed M) (T' F).val =
      (T ⟨wallProduct h (D.crossed M) F.val, entire_wallProduct h _ F.property⟩).val)
    (F : entireSeries) :
    agreesThrough M z (i.transfer j ((B j).act (D.image F.val))) ((cutChart D (B i)).act (T' F).val) := by
  let F' : entireSeries := ⟨D.image F.val, D.entire_image F.property⟩
  let G : entireSeries := ⟨wallProduct h (D.crossed M) F.val, entire_wallProduct h _ F.property⟩
  have h₁ := transfer_act_of_coords b e T hT₀ hZ hV F'
  have h₂ : EqBelow (M + 1) (T F').val (pull (D.image base) (D.image X) (T' F).val) := by
    have ht := hT F' G (D.image_spec F.val M)
    have ha := D.pull_approx M (T' F).property
    rw [hInter F] at ha
    exact ht.trans ha.symm
  intro k hk
  rw [h₁ k hk, D.cutChart_act (B i) (T' F).property]
  unfold ChartMap.act
  exact coeff_pull_congr fun j hj ↦ (h₂ j (Nat.lt_succ_of_le (hj.trans hk))).eventuallyEq

/-- A standard presentation at one cut gives a presentation at any larger cut.
The finite crossing products stabilize in each coefficient, which permits one
chart map to serve every height. -/
theorem LocalStandard.move_cut_forward {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S}
    {h : Walls d} {μ ν : ℝ} {B : g.Chart → ChartMap}
    (hμ : LocalStandard g Ω h μ B) (hμν : μ ≤ ν) :
    ∃ D : CutTower h μ ν, LocalStandard g Ω h ν (fun i ↦ cutChart D (B i)) := by
  classical
  obtain ⟨b, hLoc⟩ := hμ
  let old (n : ℕ) := (hLoc n).choose
  have hold (n : ℕ) : IsSlopeList d μ n (old n) := (hLoc n).choose_spec.1
  let next (n : ℕ) := (exists_isSlopeList d ν n).choose
  have hnext (n : ℕ) : IsSlopeList d ν n (next n) := (exists_isSlopeList d ν n).choose_spec
  let cross (n : ℕ) := (standardStep_move_cut_forward (hold n) (hnext n) hμν h).choose
  have hcross (n : ℕ) :=
    (standardStep_move_cut_forward (hold n) (hnext n) hμν h).choose_spec
  let D : CutTower h μ ν := ⟨cross, fun n ↦ (hcross n).1, fun n ↦ (hcross n).2.1⟩
  let B' (i : g.Chart) := cutChart D (B i)
  have b' : Adapted g Ω B' := D.adapted b
  refine ⟨D, b', fun M ↦ ⟨next M, hnext M, ?_⟩⟩
  intro i j a b₀ z hz hw
  apply iterate_coords_of_zero_one b' h (next M) M ?_ ?_ b₀ i j a z hz hw
  · intro i j a z hz hw
    let e : Overlap i j z (d.shift (a, 0) z) := ⟨hz, hw, d.proj_shift _ _⟩
    let T := deckIntAlgHom d a
    have hTb : (T entireBase).val = base + C (fun _ ↦ (a : ℂ)) :=
      deckPull_int_base d a
    have hTX : (T entireNormal).val = X := deckInt_X d a
    have hT₀ : coeff 0 (T entireNormal).val = 0 := by rw [hTX, coeff_zero_X]
    have hOld := (hLoc M).choose_spec.2 i j a 0 z hz hw
    have hI (F : entireSeries) : wallProduct h (D.crossed M) (T F).val =
        (T ⟨wallProduct h (D.crossed M) F.val, entire_wallProduct h _ F.property⟩).val :=
      (wallProduct_int_commutes h _ a F.val).symm
    have h₁ (F : entireSeries) :=
      cutChart_transfer D b e T T hT₀
        (by simpa only [hTb, Function.iterate_zero_apply] using hOld.1)
        (by simpa only [hTX, Function.iterate_zero_apply] using hOld.2)
        (fun _ _ h ↦ h.deckPull d (a, 0)) hI F
    refine ⟨?_, ?_⟩
    · have hh := h₁ entireBase
      rw [hTb] at hh
      simpa only [entireBase, B', cutChart, Patch.transfer, Patch.transZ, Patch.transT,
        alongTransition] using hh
    · rw [show X * (B' j).R = (B j).act (D.image X) from cutChart_normal D (B j)]
      have hh := h₁ entireNormal
      rw [hTX] at hh
      simpa only [entireNormal, B', Patch.transfer, Patch.transZ, Patch.transT,
        alongTransition] using hh
  · intro i j a z hz hw
    let e : Overlap i j z (d.shift (a, 1) z) := ⟨hz, hw, d.proj_shift _ _⟩
    let A := deckIntAlgHom d a
    let T := (standardStepAlgHom h (old M)).comp A
    let T' := (standardStepAlgHom h (next M)).comp A
    have hT (F : entireSeries) : (T F).val = standardStep h (old M) (deckPull d (a, 0) F.val) := by
      change (standardStepAlgHom h (old M) (A F)).val = _
      rw [standardStepAlgHom_apply, deckIntAlgHom_apply]
    have hT' (F : entireSeries) : (T' F).val = standardStep h (next M) (deckPull d (a, 0) F.val) := by
      change (standardStepAlgHom h (next M) (A F)).val = _
      rw [standardStepAlgHom_apply, deckIntAlgHom_apply]
    have hT₀ : coeff 0 (T entireNormal).val = 0 := by
      funext y
      rw [hT, show entireNormal.val = (X : Series) by rfl, deckInt_X, coeff_zero_standardStep, coeff_zero_X]
      rfl
    have hTb : (T entireBase).val = standardStep h (old M) (base + C (fun _ ↦ (a : ℂ))) := by
      rw [hT, show entireBase.val = base by rfl, deckPull_int_base]
    have hTX : (T entireNormal).val = standardStep h (old M) X := by
      rw [hT, show entireNormal.val = (X : Series) by rfl, deckInt_X]
    have hT'b : (T' entireBase).val = standardStep h (next M) (base + C (fun _ ↦ (a : ℂ))) := by
      rw [hT', show entireBase.val = base by rfl, deckPull_int_base]
    have hT'X : (T' entireNormal).val = standardStep h (next M) X := by
      rw [hT', show entireNormal.val = (X : Series) by rfl, deckInt_X]
    have hOld := (hLoc M).choose_spec.2 i j a 1 z hz hw
    have hI (F : entireSeries) : wallProduct h (D.crossed M) (T' F).val =
        (T ⟨wallProduct h (D.crossed M) F.val, entire_wallProduct h _ F.property⟩).val := by
      rw [hT', hT, wallProduct_int_commutes]
      exact (hcross M).2.2 _ (A F).property
    have hcongr (F G : entireSeries) (he : EqBelow (M + 1) F.val G.val) :
        EqBelow (M + 1) (T F).val (T G).val := by
      rw [hT, hT]
      exact (he.deckPull d (a, 0)).standardStep h (old M)
    have h₁ (F : entireSeries) :=
      cutChart_transfer D b e T T' hT₀
        (by simpa only [hTb, Function.iterate_one] using hOld.1)
        (by simpa only [hTX, Function.iterate_one] using hOld.2)
        hcongr hI F
    refine ⟨?_, ?_⟩
    · have hh := h₁ entireBase
      rw [hT'b] at hh
      simpa only [entireBase, B', cutChart, Patch.transfer, Patch.transZ, Patch.transT,
        alongTransition] using hh
    · rw [show X * (B' j).R = (B j).act (D.image X) from cutChart_normal D (B j)]
      have hh := h₁ entireNormal
      rw [hT'X] at hh
      simpa only [entireNormal, B', Patch.transfer, Patch.transZ, Patch.transT,
        alongTransition] using hh

theorem Presents.move_cut_forward {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S}
    {h : Walls d} {μ ν : ℝ} (_hΩ : Normalized g Ω) (hμ : Presents g Ω h μ) (hμν : μ ≤ ν) :
    Presents g Ω h ν := by
  obtain ⟨B, hB⟩ := hμ
  obtain ⟨D, hD⟩ := hB.move_cut_forward hμν
  exact ⟨fun i ↦ cutChart D (B i), hD⟩

end EllipticNeighborhoods
