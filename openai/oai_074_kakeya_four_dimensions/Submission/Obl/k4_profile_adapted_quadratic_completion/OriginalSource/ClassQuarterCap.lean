import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.QuadraticClassBaseCap
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.QuarterCoreMass
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.IsotropicFrameBounds

/-! Transport the FINER class base cap into the exact native core used by
the sheet-band volume estimate. The physical clock cube remains explicit;
it is never replaced by an old-band or posterior density. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_clean_cover_graph_atlas

noncomputable section

def quarterPhysicalJacobian {W : ℕ} (p : OriginalPath W) (b : Fin p.C) (r : ℝ) : ENNReal :=
  ENNReal.ofReal (originalClockLength p b * |(p.frame b).det|) *
    ENNReal.ofReal ((2 * p.κ) ^ 3) * ENNReal.ofReal ((4 * r) ^ 3)

/-- Any actual finer-query physical base cap transports through the SAME
original packet and exact quarter-core coordinates. -/
theorem original_quarter_base_cap {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (μ : Measure Incidence) (C : ENNReal) (hcap : μ.map basePoint ≤ C • volume)
    (c : Base) {r : ℝ} (hr : 0 < r) :
    μ.map (quarterNativePoint p b hQ hκ c r) ≤
      (C * quarterPhysicalJacobian p b r) • volume := by
  have hnorm := normalized_base_law_le (μ.map basePoint) C hcap
    (originalClockStart p b) (originalClockLength p b)
    (p.center b) (p.velocity b) (p.frame b) (originalClockLength_pos p b) hQ
  change (μ.map basePoint).map (originalBaseEncoding p b hQ) ≤
    (C * ENNReal.ofReal (originalClockLength p b * |(p.frame b).det|)) • volume at hnorm
  rw [Measure.map_map (originalBaseEncoding p b hQ).measurable measurable_obsBase] at hnorm
  have hunit := unit_base_cap p.κ hκ _ _ hnorm
  rw [Measure.map_map (unitBaseEncoding p.κ hκ).measurable
    ((originalBaseEncoding p b hQ).measurable.comp measurable_obsBase)] at hunit
  change μ.map (originalUnitBaseEncoding p b hQ hκ ∘ basePoint) ≤
    ((C * ENNReal.ofReal (originalClockLength p b * |(p.frame b).det|)) *
      ENNReal.ofReal ((2 * p.κ) ^ 3)) • volume at hunit
  have heuc := Measure.map_mono hunit (PiLp.volume_preserving_toLp (Fin 3)).measurable
  rw [Measure.map_smul _ (PiLp.volume_preserving_toLp (Fin 3)).measurable.aemeasurable,
    (PiLp.volume_preserving_toLp (Fin 3)).map_eq] at heuc
  rw [Measure.map_map (PiLp.volume_preserving_toLp (Fin 3)).measurable
    ((originalUnitBaseEncoding p b hQ hκ).measurable.comp measurable_obsBase)] at heuc
  change μ.map (unitBasePoint p b hQ hκ) ≤
    ((C * ENNReal.ofReal (originalClockLength p b * |(p.frame b).det|)) *
      ENNReal.ofReal ((2 * p.κ) ^ 3)) • volume at heuc
  have hquarter := nativeCoreCoordinates_cap c hr _ _ heuc
  rw [Measure.map_map (measurable_nativeCoreCoordinates c r)
    (measurable_unitBasePoint p b hQ hκ)] at hquarter
  change μ.map (nativeCoreCoordinates c r ∘ unitBasePoint p b hQ hκ) ≤ _
  simpa only [quarterPhysicalJacobian, mul_assoc] using hquarter

/-- A measurable true sheet-band support can be charged using the finer
CLASS cap after the exact physical change of coordinates. -/
theorem original_mass_le_quarter_volume {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (μ : Measure Incidence) (C : ENNReal) (hcap : μ.map basePoint ≤ C • volume)
    (c : Base) {r : ℝ} (hr : 0 < r)
    (V : Set Base) (hV : MeasurableSet V)
    (hsupport : ∀ᵐ z ∂μ, quarterNativePoint p b hQ hκ c r z ∈ V) :
    μ univ ≤ (C * quarterPhysicalJacobian p b r) * volume V := by
  have hquarter := original_quarter_base_cap p b hQ hκ μ C hcap c hr
  have hm : μ.map (quarterNativePoint p b hQ hκ c r) V = μ univ := by
    rw [Measure.map_apply (measurable_quarterNativePoint p b hQ hκ c r) hV]
    apply measure_congr
    filter_upwards [hsupport] with z hz
    exact propext (iff_true_intro hz)
  exact hm ▸ hquarter V

section Original

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σ)

include hp in
theorem quarterPhysicalJacobian_le (hN : 1 ≤ N) (b : Fin p.C)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    quarterPhysicalJacobian p b r ≤ ENNReal.ofReal
      (512 * p.κ ^ 3 * N ^ (2 * δ₀ * L) * (originalClockLength p b) ^ 3) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hq : 0 < originalClockLength p b := originalClockLength_pos p b
  have hdet := (original_isotropic_det_bounds hp hN b).2
  have hJ : originalClockLength p b * |(p.frame b).det| ≤
      N ^ (2 * δ₀ * L) * (originalClockLength p b) ^ 3 := by
    apply (mul_le_mul_of_nonneg_left hdet hq.le).trans_eq
    ring
  have hr : (4 * r) ^ 3 ≤ (64 : ℝ) := by
    calc
      _ ≤ (4 * (1 : ℝ)) ^ 3 := by gcongr
      _ = _ := by norm_num
  rw [quarterPhysicalJacobian, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (N ^ (2 * δ₀ * L) * (originalClockLength p b) ^ 3) * (2 * p.κ) ^ 3 * 64 := by gcongr
    _ = _ := by ring

end Original
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
