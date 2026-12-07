import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeFormattedSource
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeOriginalFrames
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ClassCellNumerics
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ForgetCellTags

/-! Exact transport of the actual physical coarse-cell cap into the T1
native actualBaseCell law. The same original clock is retained, including
the world weight already present in the physical cap. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal
open Submission.Lib.K4ChartLifting
open Submission.Obl.k4_initial_horizon_bound (actualBaseCell measurable_actualBaseCell)
open Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow (physicalStart physicalVelocity)

set_option autoImplicit false
noncomputable section

def nativeIntegerCell (D : ℕ) (z : Incidence) : Fin 3 → ℤ :=
  fun i => ⌊(D : ℝ) * basePoint z i⌋

def integerPhysicalCell (cell : ℕ × (Fin 2 → ℤ)) : Fin 3 → ℤ :=
  Fin.cons (cell.1 : ℤ) cell.2

theorem basePoint_normInc (F : Frame) (hq : F.q ≠ 0) (z : Incidence) :
    basePoint (F.normInc z) = F.obsBase (basePoint z) := by
  have hh := congrArg Prod.fst (F.obs_normInc hq 0 1 1 one_ne_zero z)
  change basePoint (F.normInc z) = F.obsBase (basePoint z) at hh
  exact hh

theorem nativeIntegerCell_actualBaseCell (D : ℕ) (z : Incidence) (ht : 0 ≤ z.2) :
    nativeIntegerCell D z = integerPhysicalCell (actualBaseCell D physicalStart physicalVelocity z) := by
  funext i
  fin_cases i
  · change ⌊(D : ℝ) * z.2⌋ = (⌊(D : ℝ) * z.2⌋₊ : ℤ)
    exact (Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) ht)).symm
  · rfl
  · rfl

/-- The exact native clock law converts every actual physical cell cap
to a native T1 cell cap. There is no posterior or selected-prior division. -/
theorem native_coarse_cell_mass_le (F : Frame) (hq : 0 < F.q)
    (physical native : Measure Incidence)
    (hlaw : ENNReal.ofReal F.q • native = physical.map F.normInc)
    (htime : ∀ᵐ z ∂physical, 0 ≤ (F.normInc z).2)
    (D : ℕ) (hD : 0 < D) {qchild Λ : ℝ} (hqchild : 0 < qchild) (hΛ : 0 ≤ Λ)
    (hclock : (D : ℝ) * qchild = F.q)
    (hcap : ∀ code : Fin 3 → ℤ,
      physical {z | ∀ i : Fin 3, ⌊(D : ℝ) * F.obsBase (basePoint z) i⌋ = code i} ≤
        ENNReal.ofReal (Λ * qchild ^ 3)) :
    ∀ cell : ℕ × (Fin 2 → ℤ),
      native (actualBaseCell D physicalStart physicalVelocity ⁻¹' {cell}) ≤
        ENNReal.ofReal (Λ * F.q ^ 2 / (D : ℝ) ^ 3) := by
  intro cell
  let U := actualBaseCell D physicalStart physicalVelocity ⁻¹' {cell}
  have hU : MeasurableSet U :=
    (measurable_actualBaseCell D physicalStart physicalVelocity
      (by unfold physicalStart; fun_prop) (by unfold physicalVelocity; fun_prop))
        (measurableSet_singleton cell)
  have heq : ENNReal.ofReal F.q * native U = physical (F.normInc ⁻¹' U) := by
    rw [← smul_eq_mul, ← Measure.smul_apply, hlaw, Measure.map_apply F.measurable_normInc hU]
  have hsub : physical (F.normInc ⁻¹' U) ≤
      physical {z | ∀ i : Fin 3,
        ⌊(D : ℝ) * F.obsBase (basePoint z) i⌋ = integerPhysicalCell cell i} := by
    apply measure_mono_ae
    filter_upwards [htime] with z hz hmem
    have hcell : actualBaseCell D physicalStart physicalVelocity (F.normInc z) = cell := hmem
    have hh := nativeIntegerCell_actualBaseCell D (F.normInc z) hz
    rw [hcell] at hh
    intro i
    have hi := congrFun hh i
    simpa only [nativeIntegerCell, basePoint_normInc F hq.ne'] using hi
  have hmass := (le_of_eq heq).trans (hsub.trans (hcap _))
  have hdiv : native U ≤ ENNReal.ofReal (Λ * qchild ^ 3) / ENNReal.ofReal F.q :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hq)))
      (Or.inl ENNReal.ofReal_ne_top)).2 (by simpa only [mul_comm] using hmass)
  apply hdiv.trans_eq
  rw [← ENNReal.ofReal_div_of_pos hq]
  congr 1
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hchild : qchild = F.q / (D : ℝ) := by
    apply (eq_div_iff hDr.ne').mpr
    simpa only [mul_comm] using hclock
  rw [hchild]
  field_simp
  <;> ring

theorem native_coarse_cell_real_cap (F : Frame) (hq : 0 < F.q)
    (physical native : Measure Incidence)
    (hlaw : ENNReal.ofReal F.q • native = physical.map F.normInc)
    (htime : ∀ᵐ z ∂physical, 0 ≤ (F.normInc z).2)
    (D : ℕ) (hD : 0 < D) {qchild Λ : ℝ} (hqchild : 0 < qchild) (hΛ : 0 ≤ Λ)
    (hclock : (D : ℝ) * qchild = F.q)
    (hcap : ∀ code : Fin 3 → ℤ,
      physical {z | ∀ i : Fin 3, ⌊(D : ℝ) * F.obsBase (basePoint z) i⌋ = code i} ≤
        ENNReal.ofReal (Λ * qchild ^ 3)) :
    ∀ cell : ℕ × (Fin 2 → ℤ),
      native.real (actualBaseCell D physicalStart physicalVelocity ⁻¹' {cell}) ≤
        (Λ * F.q ^ 2) / (D : ℝ) ^ 3 := by
  intro cell
  have hh := native_coarse_cell_mass_le F hq physical native hlaw htime D hD hqchild hΛ hclock hcap cell
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ Λ * F.q ^ 2 / (D : ℝ) ^ 3)] at ht
  exact ht

/-- Direct T1 interface for the actual finer-class cube estimate. Its
native coefficient is `omega * q_parent^2 * N^(-f_class+error) * C`.
All original world and clock factors remain available for comparison with
the old class density floor. -/
theorem native_class_cube_cell_cap (F : Frame) (hq : 0 < F.q)
    (physical native : Measure Incidence)
    (hlaw : ENNReal.ofReal F.q • native = physical.map F.normInc)
    (htime : ∀ᵐ z ∂physical, 0 ≤ (F.normInc z).2)
    (D : ℕ) (hD : 0 < D) {qchild N ω C : ℝ}
    (hqchild : 0 < qchild) (hN : 0 < N) (hω : 0 ≤ ω) (hC : 0 ≤ C)
    (hclock : (D : ℝ) * qchild = F.q) (fclass err : ℝ)
    (hcap : ∀ code : Fin 3 → ℤ,
      physical {z | ∀ i : Fin 3, ⌊(D : ℝ) * F.obsBase (basePoint z) i⌋ = code i} ≤
        classCubeScale ω qchild N fclass err * ENNReal.ofReal C) :
    ∀ cell : ℕ × (Fin 2 → ℤ),
      native.real (actualBaseCell D physicalStart physicalVelocity ⁻¹' {cell}) ≤
        (ω * F.q ^ 2 * N ^ (-fclass + err) * C) / (D : ℝ) ^ 3 := by
  have heq : classCubeScale ω qchild N fclass err * ENNReal.ofReal C =
      ENNReal.ofReal ((ω * N ^ (-fclass + err) * C) * qchild ^ 3) := by
    calc
      _ = ENNReal.ofReal ω * ENNReal.ofReal (C * qchild ^ 3 * N ^ (-fclass + err)) := by
        simpa only [Real.rpow_zero, mul_one, add_zero] using
          classCubeScale_mul_power hN hqchild.le ω fclass err C 0
      _ = _ := by
        rw [← ENNReal.ofReal_mul hω]
        congr 1
        ring
  have hh := native_coarse_cell_real_cap F hq physical native hlaw htime D hD hqchild
    (by positivity : 0 ≤ ω * N ^ (-fclass + err) * C) hclock
    (fun code => (hcap code).trans_eq heq)
  intro cell
  convert hh cell using 1 <;> ring

/-- Every actual class incidence has nonnegative normalized time in its
unchanged original parent frame; later class and shading cuts inherit it. -/
theorem AtlasData.Valid.counted_norm_time_nonneg {W m Mf Df qd : ℕ}
    {p : OriginalPath W} {a : AtlasData p} {N L gain α e : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory} {E : Fin W → Set Incidence}
    {B : Fin W → ℝ} {s : ℕ → ℝ} {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν E B m s gain Mf Df qd α e H)
    (v : Fin a.n) (z : Incidence) (hz : z ∈ a.counted v) :
    0 ≤ ((originalPlankFrame p (a.original v)).normInc z).2 := by
  have hlev := (ha.2.2.2.2.2.2.2.2.1 v).1
  have hsup := (ha.2.2.2.2.2.2.2.2.1 v).2.1.2.2.2.2.2.2.2.2.2.2.1 z hz
  change 0 ≤ (z.2 - originalClockStart p (a.original v)) / originalClockLength p (a.original v)
  apply div_nonneg ?_ (originalClockLength_pos _ _).le
  apply sub_nonneg.mpr
  dsimp [originalClockStart]
  rw [hlev]
  exact hsup.2.2.1.1

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
