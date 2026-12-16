module

public import FormalNeighborhoods.Completion.Parameters
public import FormalNeighborhoods.Formal.Family.Walls

/-!
# Marked normal form in analytic families

Pointwise marked normalizations of a jointly analytic family of charts have jointly analytic coefficients when the volume and leading multiplier data are analytic.
-/

public section
noncomputable section

namespace FormalNeighborhoods
open PowerSeries Filter WallConstantTerm
open scoped Topology

variable {u : Series} {d : Data} {μ : ℝ} {G H : ChartMap}

private theorem Normalizes.leading_one {h : Walls d} (hb : Normalizes G u 1 h μ H) :
    coeff 0 G.Z = (fun z ↦ z + d.τ) ∧ coeff 0 G.R = d.factor (0,1) := by
  have he := hb.base_equation
  have hb₀ := hb.wallStage (M := 1)
  have hz : coeff 0 G.Z = (fun z ↦ z + d.τ) := by
    funext z
    have e := congrFun (congrArg (coeff 0) he) z
    simp only [ChartMap.act, Series.coeff_zero_pull, hb₀.leadingZ, id_eq, (standardChart_leading h μ).1] at e
    exact e
  refine ⟨hz, ?_⟩
  let S := standardChart h μ
  obtain ⟨ss, hs⟩ := exists_isSlopeList d μ 0
  obtain ⟨_, _, _, _, _, _, _, hE⟩ := hb
  have hr := PowerSeries.jet_eq_jet_iff.mp (hE 0 ss hs).2 1 (by decide)
  have hS := (standardChart_agree h hs).2
  have he' : coeff 1 (G.act (X * H.R)) = coeff 1 (H.act (X * S.R)) := by
    rw [hr, ← finiteStandardChart_transverse]
    exact (H.act_agree (AgreeBelow.x_mul_series hS)).symm 1 (by decide)
  rw [← H.act_transverse, ← S.act_transverse,
    ← ChartMap.compose_act hb₀.entireZ hb₀.entireR Entire.X,
    ← ChartMap.compose_act (standardChart_regular h μ).1 (standardChart_regular h μ).2.1 Entire.X,
    ChartMap.act_transverse, ChartMap.act_transverse, coeff_succ_X_mul, coeff_succ_X_mul] at he'
  funext z
  have hmk := congrFun he' z
  have hmul (A B : Series) : coeff 0 (A*B) = coeff 0 A * coeff 0 B := by simp
  simp only [ChartMap.compose, hmul, Pi.mul_apply, ChartMap.act, Series.coeff_zero_pull,
    hb₀.leadingZ, hb₀.leadingR, Pi.one_apply, mul_one, one_mul, id_eq,
    (standardChart_leading h μ).2] at hmk
  exact hmk

private theorem WallStage.discrepancy_periodic_one {h k : Walls d} {A B : ChartMap} {m : ℕ}
    (h₀ : coeff 0 u = 1) (hm : 0 < m) (ha : WallStage G u 1 h μ m A) (hb : Normalizes G u 1 k μ B)
    {ss : List ℚ} (hs : IsSlopeList d μ m ss) :
    Function.Periodic (WallStage.discrepancy G A 1 h μ m) 1 := by
  have hb₀ := hb.wallStage (M := m)
  have hl := hb.leading_one
  have hMark (z : ℂ) : coeff 0 G.R z * (1 : ℂ → ℂ) (z+d.τ) =
      d.factor (0,1) z * (1 : ℂ → ℂ) z := by simp only [hl.2, Pi.one_apply]
  obtain ⟨hPrev,hZ,hR⟩ := WallStage.unique h₀ hl.1 hMark (fun _ ↦ one_ne_zero) ha hb₀
  let S := standardChart h μ
  let T := standardChart k μ
  have hST : AgreeBelow m S.Z T.Z :=
    ((standardChart_agree h hs).1.mono (Nat.le_succ m)).trans
      ((poleStandardStep_agree hPrev ss 0 Series.base).trans
        ((standardChart_agree k hs).1.mono (Nat.le_succ m)).symm)
  let Δ (z : ℂ) := coeff m A.Z z - coeff m B.Z z
  have pΔ : Function.Periodic Δ 1 := by
    intro z
    have ha := ha.periodicZ m z
    have hb := hb₀.periodicZ m z
    simp only [map_sub, Pi.sub_apply] at ha hb
    dsimp only [Δ]
    linear_combination ha - hb
  have pf : Function.Periodic (d.factor (0,1)) 1 := by
    rw [← (standardChart_leading k μ).2]
    exact (standardChart_regular k μ).2.2.2 0
  have he (z : ℂ) :
      WallStage.discrepancy G A 1 h μ m z =
        (kappa/m) * (Δ (z+d.τ) * d.factor (0,1) z ^ m -
          (m : ℂ) / kappa * wallDegree (h-k) m ss z - Δ z) := by
    have h1 := G.act_difference_top ha.entireZ hb₀.entireZ hZ z
    have h2 := A.act_difference_top (standardChart_regular h μ).1 (standardChart_regular k μ).1 hST z
    have h3 := ChartMap.act_difference_chart_top hm hZ hR (F := T.Z) z
    rw [hl.1, hl.2, hb.base_equation] at h1
    rw [ha.leadingZ, id_eq, ha.leadingR, Pi.one_apply, one_pow, mul_one,
      standardChart_wall_update hm hPrev hs] at h2
    have hd (w : ℂ) : deriv (coeff 0 T.Z) w = 1 := by
      rw [(standardChart_leading k μ).1]
      exact ((hasDerivAt_id w).add_const d.τ).deriv
    rw [hd, one_mul] at h3
    unfold WallStage.discrepancy
    simp only [Pi.one_apply, one_pow, div_one, ChartMap.compose]
    dsimp only [Δ]
    change coeff m (G.act A.Z) z - coeff m (B.act T.Z) z =
      _ at h1
    change coeff m (A.act S.Z) z - coeff m (A.act T.Z) z =
      _ at h2
    linear_combination (kappa/m) * (h1 - h2 - h3)
  intro z
  rw [he, he, add_right_comm z 1 d.τ, pΔ, pΔ, pf, wallDegree_periodic (h-k) m ss z]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

private theorem joint_adapted {u : P → Series} {p : P} (hu : JointAnalyticAt u p) :
    JointAnalyticAt (fun t ↦ (adaptedChart (u t) 1).R) p := by
  have he (m : ℕ) : JointAnalyticAt (fun t ↦ adaptedStage (u t) 1 m) p := by
    induction m with
    | zero => simpa [adaptedStage] using (JointAnalyticAt.one p)
    | succ m ih =>
      let R := fun t ↦ adaptedStage (u t) 1 m
      have hr : JointAnalyticAt (fun t ↦ euler (R t)) p := fun j z ↦ by
        exact ((analyticAt_const (v := (j : ℂ))).mul (ih j z)).congr
          (Eventually.of_forall fun q ↦ by simp [coeff_euler,R])
      have h := hr.sub ((hu.sub (.one p)).mul ih)
      rw [show (fun t ↦ adaptedStage (u t) 1 (m+1)) = fun t ↦
        R t - monomial (m+1) (fun z ↦ coeff (m+1) (volumeError (u t) (R t)) z /
          ((m : ℂ) + 1)) from rfl]
      apply ih.sub
      intro j z
      simp only [coeff_monomial]
      by_cases hj : j = m+1
      · simp only [ite_eq_left hj]
        exact (h (m+1) z).div_const
      · simp only [ite_eq_right hj,Pi.zero_apply]
        exact analyticAt_const
  intro m z
  simp only [adaptedChart,coeff_mk]
  exact he m m z

private theorem initial_wallStage (d : Data) (G : ChartMap) (μ : ℝ)
    (hGZ : coeff 0 G.Z = fun z ↦ z + d.τ)
    (eu : Entire u) (pu : PeriodicSeries u) (h₀ : coeff 0 u = 1) :
    WallStage (d := d) G u 1 0 μ 1 (adaptedChart u 1) := by
  have h := adaptedChart_regular eu pu (differentiable_const (1 : ℂ)) (fun _ ↦ rfl)
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,(adaptedChart_leading u 1).1,
    (adaptedChart_leading u 1).2,adaptedChart_logJac u 1 h₀,?_⟩
  intro j hj
  rw [Nat.lt_one_iff.mp hj]
  funext z
  simp only [ChartMap.act, Series.coeff_zero_pull, (adaptedChart_leading u 1).1,
    (standardChart_leading (0 : Walls d) μ).1, hGZ, id_eq]

/-- Joint analytic dependence of a normalization with a varying logarithmic volume density. -/
theorem normal_form_family_of_volume [FiniteDimensional ℂ P] {n : ℕ} (hn : 0 < n)
    {U : Set P} (hu : IsOpen U) {τ : P → ℂ} (τpos : ∀ p, 0 < (τ p).im)
    (hτ : AnalyticOnNhd ℂ τ U) (μ : ℝ) (G B : P → ChartMap) (u : P → Series)
    (h : P → (m : ℕ) → Fin (n*m) → ℂ)
    (hGZ : ∀ p ∈ U, JointAnalyticAt (fun t ↦ (G t).Z) p)
    (hGR : ∀ p ∈ U, JointAnalyticAt (fun t ↦ (G t).R) p)
    (eu : ∀ p ∈ U, JointAnalyticAt u p)
    (pu : ∀ p ∈ U, PeriodicSeries (u p))
    (h₀ : ∀ p ∈ U, coeff 0 (u p) = 1)
    (hNorm : ∀ p ∈ U, Normalizes (d := ⟨n,hn,τ p,τpos p⟩) (G p) (u p) 1 (h p) μ (B p)) :
    (∀ k, AnalyticOnNhd ℂ (fun q : P × ℂ ↦
      (coeff k (B q.1).Z q.2, coeff k (B q.1).R q.2)) (U ×ˢ Set.univ)) ∧
    ∀ m i, AnalyticOnNhd ℂ (fun p ↦ h p m i) U := by
  classical
  let d (p : P) : Data := ⟨n,hn,τ p,τpos p⟩
  have hStage (m : ℕ) : ∃ (A : P → ChartMap)
      (w : P → (j : ℕ) → Fin (n*j) → ℂ),
      (∀ p (hp : p ∈ U), WallStage (d := d p) (G p) (u p) 1 (w p) μ (m+1) (A p)) ∧
      (∀ p ∈ U, JointAnalyticAt (fun t ↦ (A t).Z) p ∧ JointAnalyticAt (fun t ↦ (A t).R) p) ∧
      (∀ j i, AnalyticOnNhd ℂ (fun p ↦ w p j i) U) := by
    induction m with
    | zero =>
      refine ⟨fun p ↦ adaptedChart (u p) 1, fun _ ↦ 0, ?_, ?_, ?_⟩
      · intro p hp
        exact initial_wallStage (d p) (G p) μ (hNorm p hp).leading_one.1
          (eu p hp).entire (pu p hp) (h₀ p hp)
      · exact fun p hp ↦ ⟨.base p,joint_adapted (eu p hp)⟩
      · exact fun _ _ _ _ ↦ analyticAt_const
    | succ m ih =>
      obtain ⟨A,w,hA,eA,ew⟩ := ih
      let l := m+1
      have hl : 0 < l := Nat.zero_lt_succ _
      let R (p : P) := WallStage.discrepancy (G p) (A p) 1 (d := d p) (w p) μ l
      obtain ⟨ss,hs⟩ := exists_isSlopeList (d (0 : P)) μ l
      have hs' (p : P) : IsSlopeList (d p) μ l ss := hs
      have pR (p : P) (hp : p ∈ U) : Function.Periodic (R p) 1 :=
        WallStage.discrepancy_periodic_one (h₀ p hp) hl (hA p hp) (hNorm p hp) (hs' p)
      have eR : AnalyticOnNhd ℂ (fun q : P × ℂ ↦ R q.1 q.2) (U ×ˢ Set.univ) := by
        intro q hq
        have hS := JointAnalyticAt.standardChart hn τpos (hτ q.1 hq.1)
          (fun j i ↦ ew j i q.1 hq.1) μ
        have e₁ := (hGZ q.1 hq.1).act (hGR q.1 hq.1) (eA q.1 hq.1).1 l q.2
        have e₂ := (eA q.1 hq.1).1.act (eA q.1 hq.1).2 hS.1 l q.2
        have he := (analyticAt_const (v := kappa / (l : ℂ))).mul (e₁.sub e₂)
        exact he.congr (Eventually.of_forall fun q ↦ by
          simp only [R, WallStage.discrepancy, ChartMap.compose, Pi.one_apply, one_pow, div_one,
            Pi.mul_apply, Pi.sub_apply])
      obtain ⟨v,K,ev,eK,hK⟩ := wall_degree_split_family hn τpos hl hu hτ μ hs' eR pR
      let A' (p : P) := (A p).compose (flowChart (monomial l (-K p)))
      let w' (p : P) : Walls (d p) := w p + Pi.single l (v p)
      refine ⟨A', w', ?_, ?_, ?_⟩
      · intro p hp
        have hLead := (hNorm p hp).leading_one
        have hMark (z : ℂ) : coeff 0 (G p).R z * (1 : ℂ → ℂ) (z+(d p).τ) =
            (d p).factor (0,1) z * (1 : ℂ → ℂ) z := by simp only [hLead.2, Pi.one_apply,d]
        exact ((hA p hp).next_of_split hl (hGZ p hp).entire (hGR p hp).entire
          hLead.1 hMark (fun _ ↦ one_ne_zero) (hs' p) (hK p hp).1 (hK p hp).2.1 (hK p hp).2.2).1
      · intro p hp
        have eQ : JointAnalyticAt (fun t ↦ monomial l (-K t)) p := by
          intro j z
          simp only [coeff_monomial]
          by_cases hj : j = l
          · simp only [ite_eq_left hj, Pi.neg_apply]
            exact (eK (p,z) ⟨hp,Set.mem_univ _⟩).neg
          · simp only [ite_eq_right hj, Pi.zero_apply]
            exact analyticAt_const
        have eC := eQ.flowChart
        exact (eA p hp).1.compose (eA p hp).2 eC.1 eC.2
      · intro j i p hp
        have eV : AnalyticAt ℂ (fun p ↦ (Pi.single l (v p) : Walls (d p)) j i) p := by
          by_cases hj : j = l
          · subst j
            simpa only [Pi.single_eq_same] using ev i p hp
          · simp only [Pi.single_eq_of_ne hj, Pi.zero_apply]
            exact analyticAt_const
        exact ((ew j i p hp).add eV).congr (Eventually.of_forall fun _ ↦ rfl)
  have he (m : ℕ) : ∃ (A : P → ChartMap)
      (w : P → (j : ℕ) → Fin (n*j) → ℂ),
      (∀ p ∈ U, w p m = h p m ∧ coeff m (A p).Z = coeff m (B p).Z ∧
        coeff m (A p).R = coeff m (B p).R) ∧
      (∀ p ∈ U, JointAnalyticAt (fun t ↦ (A t).Z) p ∧ JointAnalyticAt (fun t ↦ (A t).R) p) ∧
      (∀ j i, AnalyticOnNhd ℂ (fun p ↦ w p j i) U) := by
    obtain ⟨A,w,ha,ea,ew⟩ := hStage m
    refine ⟨A,w,fun p hp ↦ ?_,ea,ew⟩
    have hLead := (hNorm p hp).leading_one
    have hMark (z : ℂ) : coeff 0 (G p).R z * (1 : ℂ → ℂ) (z+(d p).τ) =
        (d p).factor (0,1) z * (1 : ℂ → ℂ) z := by simp only [hLead.2, Pi.one_apply,d]
    obtain ⟨hh,hz,hr⟩ := WallStage.unique (h₀ p hp) hLead.1 hMark
      (fun _ ↦ one_ne_zero) (ha p hp) (hNorm p hp).wallStage
    exact ⟨hh m (Nat.lt_succ_self m),hz m (Nat.lt_succ_self m),hr m (Nat.lt_succ_self m)⟩
  constructor
  · intro m
    obtain ⟨A,w,haw,ea,ew⟩ := he m
    have ea' : AnalyticOnNhd ℂ (fun q : P × ℂ ↦
      (coeff m (A q.1).Z q.2, coeff m (A q.1).R q.2)) (U ×ˢ Set.univ) :=
      fun q hq ↦ ((ea q.1 hq.1).1 m q.2).prod ((ea q.1 hq.1).2 m q.2)
    exact AnalyticOnNhd.congr (hu.prod isOpen_univ) ea' (fun q hq ↦ by
      rw [(haw q.1 hq.1).2.1, (haw q.1 hq.1).2.2])
  · intro m i
    obtain ⟨A,w,haw,ea,ew⟩ := he m
    exact AnalyticOnNhd.congr hu (ew m i) (fun p hp ↦ congrFun (haw p hp).1 i)

/-- If a family of charts is jointly analytic, its pointwise marked normalizations with volume and
leading multiplier one have analytic chart coefficients and wall rows. -/
theorem normal_form_family {n r : ℕ} (hn : 0 < n) (U : Set (Parameters r))
    (hu : IsOpen U) (ht : ∀ p ∈ U, 0 < p.1.im) (μ : ℝ)
    (G B : Parameters r → ChartMap)
    (h : Parameters r → (m : ℕ) → Fin (n*m) → ℂ) :
    let hol := fun (A : Parameters r → ChartMap) ↦ ∀ k,
      AnalyticOnNhd ℂ (fun q : Parameters r × ℂ ↦
        (PowerSeries.coeff k (A q.1).Z q.2, PowerSeries.coeff k (A q.1).R q.2)) (U ×ˢ Set.univ)
    hol G → (∀ p (hp : p ∈ U),
      Normalizes (d := ⟨n, hn, p.1, ht p hp⟩) (G p) 1 1 (h p) μ (B p)) →
      hol B ∧ ∀ m i, AnalyticOnNhd ℂ (fun p ↦ h p m i) U := by
  classical
  dsimp only
  intro holG hB
  let τ (p : Parameters r) : ℂ := if 0 < p.1.im then p.1 else Complex.I
  have τpos (p : Parameters r) : 0 < (τ p).im := by
    dsimp only [τ]
    split_ifs with hp
    · exact hp
    · simp
  have hτ : AnalyticOnNhd ℂ τ U := fun p hp ↦
    analyticAt_fst.congr (Filter.mem_of_superset (hu.mem_nhds hp) fun t htp ↦ (ite_eq_left (ht t htp)).symm)
  let d (p : Parameters r) : Data := ⟨n,hn,τ p,τpos p⟩
  have hNorm (p : Parameters r) (hp : p ∈ U) :
      Normalizes (d := d p) (G p) 1 1 (h p) μ (B p) := by
    let f (u : {τ : ℂ // 0 < τ.im}) : Prop :=
      Normalizes (d := ⟨n,hn,u.1,u.2⟩) (G p) 1 1 (h p) μ (B p)
    have e : (⟨τ p,τpos p⟩ : {τ : ℂ // 0 < τ.im}) = ⟨p.1,ht p hp⟩ :=
      Subtype.ext (ite_eq_left (ht p hp))
    change f ⟨τ p,τpos p⟩
    rw [e]
    exact hB p hp
  have hGZ (p : Parameters r) (hp : p ∈ U) : JointAnalyticAt (fun t ↦ (G t).Z) p :=
    fun j z ↦ analyticAt_fst.comp (holG j (p,z) ⟨hp,Set.mem_univ _⟩)
  have hGR (p : Parameters r) (hp : p ∈ U) : JointAnalyticAt (fun t ↦ (G t).R) p :=
    fun j z ↦ analyticAt_snd.comp (holG j (p,z) ⟨hp,Set.mem_univ _⟩)
  exact normal_form_family_of_volume hn hu τpos hτ μ G B (fun _ ↦ 1) h hGZ hGR
    (fun p _ ↦ .one p) (fun _ _ i z ↦ by rw [coeff_one]; split <;> rfl)
    (fun _ _ ↦ by simp) hNorm

end FormalNeighborhoods
