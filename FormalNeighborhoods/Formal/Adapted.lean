module

public import FormalNeighborhoods.Formal.Volume.Basic

/-!
# Volume-adapted formal coordinates

Keeping the base fixed, the change of normal variable v ↦ vR has logarithmic
Jacobian u precisely when R + v ∂ᵥR = uR and R is a unit. For u₀ = 1 and
R₀ = c, the coefficient of order m > 0 is determined by
m Rₘ = ∑_{i=1}^m uᵢ Rₘ₋ᵢ. The recursion below corrects one coefficient at
a time. The undivided equation makes sense even when c vanishes.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

/-- The difference between the Euler derivative of the normal multiplier and its value required by
the volume equation. -/
def volumeError (u R : Series) : Series := euler R - (u - 1) * R

private theorem logJac_base (R : Series) : (ChartMap.mk Series.base R).logJac = R + euler R := by
  have hd : dz Series.base = 1 := Series.Axis.horizontal_base
  have he : euler Series.base = 0 := by simp [euler, Series.base]
  simp [ChartMap.logJac, hd, he]

private theorem volumeError_eq_zero_iff (u R : Series) :
    volumeError u R = 0 ↔ (ChartMap.mk Series.base R).logJac = u * R := by
  rw [volumeError, logJac_base, sub_eq_zero, sub_mul, one_mul]
  abel_nf
  constructor <;> intro h <;> linear_combination h

/-- In fixed base coordinates the volume equation is a scalar Euler equation. -/
theorem ChartMap.logJac_base_iff (u R : Series) :
    (ChartMap.mk Series.base R).logJac = u * R ↔ euler R = (u - 1) * R := by
  rw [← volumeError_eq_zero_iff, volumeError, sub_eq_zero]

private theorem volumeError_coeff_zero (u R : Series) (h₀ : coeff 0 u = 1) :
    coeff 0 (volumeError u R) = 0 := by
  have hc : coeff 0 (u - 1) = 0 := by rw [map_sub, h₀, coeff_one]; simp
  rw [volumeError, map_sub, coeff_euler, coeff_mul_at_order (m := 0) (fun j hj ↦ by omega), hc]
  simp

private theorem volumeError_agree {u R T : Series} {m : ℕ} (h : AgreeBelow m R T) :
    AgreeBelow m (volumeError u R) (volumeError u T) := by
  have hp := AgreeBelow.mul (AgreeBelow.refl m (u - 1)) h
  intro j hj
  simp only [volumeError, map_sub, coeff_euler, hp j hj, h j hj]

private theorem volumeError_top_diff {u R T : Series} {m : ℕ} (hm : 0 < m)
    (h₀ : coeff 0 u = 1) (h : AgreeBelow m R T) :
    coeff m (volumeError u R) - coeff m (volumeError u T) =
      (m : ℂ → ℂ) * (coeff m R - coeff m T) := by
  have he : coeff 0 (u - 1) = 0 := by rw [map_sub, h₀, coeff_one]; simp
  rw [volumeError, volumeError, map_sub, map_sub, sub_sub_sub_comm,
    coeff_mul_difference hm (AgreeBelow.refl m (u - 1)) h he, coeff_euler, coeff_euler]
  simp only [sub_self, zero_mul, sub_zero, mul_sub]

/-- The normal multiplier of the volume-adapted chart through the specified transverse degree. -/
def adaptedStage (u : Series) (c : ℂ → ℂ) : ℕ → Series
  | 0 => C c
  | n+1 =>
    let R := adaptedStage u c n
    R - monomial (n+1) (fun z ↦ coeff (n+1) (volumeError u R) z / ((n : ℂ) + 1))

/-- The chart with fixed base coordinate and normal multiplier determined by the normalized volume
and leading multiplier. -/
def adaptedChart (u : Series) (c : ℂ → ℂ) : ChartMap :=
  ⟨Series.base, PowerSeries.mk fun j ↦ coeff j (adaptedStage u c j)⟩

private theorem adaptedStage_agree (u : Series) (c : ℂ → ℂ) (n : ℕ) :
    AgreeBelow (n+1) (adaptedStage u c (n+1)) (adaptedStage u c n) := by
  intro j hj
  simp [adaptedStage, coeff_monomial, hj.ne]

private theorem adaptedChart_agree (u : Series) (c : ℂ → ℂ) (n : ℕ) :
    AgreeBelow (n+1) (adaptedChart u c).R (adaptedStage u c n) := by
  induction n with
  | zero =>
    intro j hj
    rw [Nat.lt_one_iff.mp hj]
    rw [adaptedChart, coeff_mk]
  | succ n ih =>
    intro j hj
    obtain h | rfl := (Nat.lt_succ_iff.mp hj).lt_or_eq
    · exact (ih j h).trans (adaptedStage_agree u c n j h).symm
    · rw [adaptedChart, coeff_mk]

theorem adaptedChart_leading (u : Series) (c : ℂ → ℂ) :
    coeff 0 (adaptedChart u c).Z = id ∧ coeff 0 (adaptedChart u c).R = c := by
  exact ⟨coeff_zero_C id, (adaptedChart_agree u c 0 0 (by decide)).trans (coeff_zero_C c)⟩

theorem adaptedChart_logJac (u : Series) (c : ℂ → ℂ) (h₀ : coeff 0 u = 1) :
    (adaptedChart u c).logJac = u * (adaptedChart u c).R := by
  apply (volumeError_eq_zero_iff u _).mp
  change volumeError u (adaptedChart u c).R = 0
  apply PowerSeries.ext
  intro m
  rw [map_zero, volumeError_agree (adaptedChart_agree u c m) m (Nat.lt_succ_self m)]
  cases m with
  | zero => exact volumeError_coeff_zero u _ h₀
  | succ n =>
    have he := volumeError_top_diff (Nat.zero_lt_succ n) h₀ (adaptedStage_agree u c n)
    have he' (z : ℂ) := congrFun he z
    funext z
    have top : coeff (n+1) (adaptedStage u c (n+1)) z =
        coeff (n+1) (adaptedStage u c n) z -
          coeff (n+1) (volumeError u (adaptedStage u c n)) z / ((n : ℂ)+1) := by simp [adaptedStage]
    specialize he' z
    simp only [Pi.sub_apply, Pi.mul_apply, Nat.cast_succ] at he'
    change coeff (n+1) (volumeError u (adaptedStage u c (n+1))) z -
      coeff (n+1) (volumeError u (adaptedStage u c n)) z = ((n : ℂ) + 1) *
        (coeff (n+1) (adaptedStage u c (n+1)) z - coeff (n+1) (adaptedStage u c n) z) at he'
    rw [top, sub_sub_cancel_left, mul_neg, mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero n)] at he'
    exact sub_eq_neg_self.mp he'

theorem adaptedChart_regular {u : Series} {c : ℂ → ℂ} (eU : Entire u) (pU : PeriodicSeries u)
    (eC : Differentiable ℂ c) (pC : Function.Periodic c 1) :
    Entire (adaptedChart u c).Z ∧ Entire (adaptedChart u c).R ∧
      PeriodicSeries ((adaptedChart u c).Z - Series.base) ∧ PeriodicSeries (adaptedChart u c).R := by
  have e1 : Entire (1 : Series) := by
    intro j z
    rw [coeff_one]
    split_ifs <;> exact analyticAt_const
  have p1 : PeriodicSeries (1 : Series) := by
    intro j z
    rw [coeff_one]
    split_ifs <;> rfl
  have h (n : ℕ) : Entire (adaptedStage u c n) ∧ PeriodicSeries (adaptedStage u c n) := by
    induction n with
    | zero =>
      refine ⟨fun j z ↦ ?_, fun j z ↦ ?_⟩
      · rw [adaptedStage, coeff_C]
        split_ifs
        · exact eC.analyticAt z
        · exact analyticAt_const
      · rw [adaptedStage, coeff_C]
        split_ifs
        · exact pC z
        · rfl
    | succ n ih =>
      have eE : Entire (volumeError u (adaptedStage u c n)) := ih.1.euler.sub ((eU.sub e1).mul ih.1)
      have pE : PeriodicSeries (volumeError u (adaptedStage u c n)) := ih.2.euler.sub ((pU.sub p1).mul ih.2)
      refine ⟨fun j z ↦ ?_, fun j z ↦ ?_⟩
      · simp only [adaptedStage, map_sub, coeff_monomial]
        apply (ih.1 j z).sub
        split_ifs
        · exact (eE (n+1) z).div_const
        · exact analyticAt_const
      · simp only [adaptedStage, map_sub, Pi.sub_apply, coeff_monomial, ih.2 j z]
        split_ifs
        · simp only [pE (n+1) z]
        · rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j z
    change AnalyticAt ℂ (coeff j Series.base) z
    rw [Series.base, coeff_C]
    split_ifs
    · exact analyticAt_id
    · exact analyticAt_const
  · intro j z
    rw [adaptedChart_agree u c j j (Nat.lt_succ_self j)]
    exact (h j).1 j z
  · intro j z
    rw [show (adaptedChart u c).Z = Series.base from rfl, sub_self]
    rfl
  · intro j
    rw [adaptedChart_agree u c j j (Nat.lt_succ_self j)]
    exact (h j).2 j

theorem adaptedChart_unique {u R : Series} {c : ℂ → ℂ} (h₀ : coeff 0 u = 1)
    (hR : coeff 0 R = c) (hJac : (ChartMap.mk Series.base R).logJac = u * R) :
    R = (adaptedChart u c).R := by
  apply PowerSeries.ext
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact hR.trans (adaptedChart_leading u c).2.symm
    · have h := volumeError_top_diff hj h₀ ih
      have hA : volumeError u (adaptedChart u c).R = 0 :=
        (volumeError_eq_zero_iff _ _).mpr (adaptedChart_logJac u c h₀)
      rw [(volumeError_eq_zero_iff _ _).mpr hJac, hA, sub_self] at h
      funext z
      have hz : (j : ℂ) * (coeff j R z - coeff j (adaptedChart u c).R z) = 0 := congrFun h.symm z
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hj.ne'))

/-- A normalized density and prescribed leading multiplier determine a unique
fixed-base solution of the undivided volume equation. -/
theorem existsUnique_adaptedChart {u : Series} (h₀ : coeff 0 u = 1) (c : ℂ → ℂ) :
    ∃! B : ChartMap, B.Z = Series.base ∧ coeff 0 B.R = c ∧ B.logJac = u * B.R := by
  refine ⟨adaptedChart u c, ⟨rfl, (adaptedChart_leading u c).2,
    adaptedChart_logJac u c h₀⟩, ?_⟩
  rintro ⟨Z, R⟩ ⟨rfl, hR, hJac⟩
  exact congrArg (ChartMap.mk Series.base) (adaptedChart_unique h₀ hR hJac)

end FormalNeighborhoods
