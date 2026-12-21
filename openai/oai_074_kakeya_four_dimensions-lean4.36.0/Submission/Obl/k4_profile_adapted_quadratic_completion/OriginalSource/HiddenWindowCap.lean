import Submission.Obl.k4_profile_adapted_quadratic_completion.PreparedSourceOccupancy
import Submission.Obl.k4_uncapped_native_capping.UWE.NativeBaseCeiling
import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.DeepGeometry

/-!
An original coarse density ceiling controls an actual moving hidden window.
This is an integrated mass statement. It makes no claim that all bins seen
somewhere in a packet occur together over any one base point.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A real hidden window of radius one coarse bin meets at most three
ORIGINAL bins at each exact base point, even when its center moves measurably. -/
theorem original_hidden_window_base_cap
    (μ ρ : Measure Incidence) (hρ : ρ ≤ μ) {B h : ℝ} (hh : 0 < h)
    (g : Observation → ENNReal) (hg : Measurable g)
    (hlaw : μ.map (observation B h) = (volume.prod Measure.count).withDensity g)
    (center : Base → ℝ) (hcenter : Measurable center) (M : ENNReal)
    (hgood : ∀ᵐ z ∂ρ,
      |B * point z.1 z.2 3 - center (observation B h z).1| ≤ h ∧
        g (observation B h z) ≤ M) :
    ρ.map (fun z => (observation B h z).1) ≤ (M * 3) • volume := by
  let H : Set Observation := {o |
    ⌊center o.1 / h⌋ - 1 ≤ o.2 ∧ o.2 ≤ ⌊center o.1 / h⌋ + 1}
  have hc : Measurable (fun o : Observation => ⌊center o.1 / h⌋) :=
    Int.measurable_floor.comp ((hcenter.comp measurable_fst).div_const h)
  have hH : MeasurableSet H :=
    (measurableSet_le (hc.sub_const 1) measurable_snd).inter
      (measurableSet_le measurable_snd (hc.add_const 1))
  have hcount (z : Base) : Measure.count {i : ℤ | (z, i) ∈ H} ≤ (3 : ENNReal) := by
    have heq : {i : ℤ | (z, i) ∈ H} =
        (↑(Finset.Icc (⌊center z / h⌋ - 1) (⌊center z / h⌋ + 1)) : Set ℤ) := by
      ext i
      simp only [H, mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc]
    rw [heq, Measure.count_apply_finset]
    norm_num [Int.card_Icc]
    omega
  apply Submission.Obl.k4_uncapped_native_capping.UWE.base_ceiling_of_counted_observation
    μ ρ hρ volume (observation B h) (Submission.Lib.K4ChartLifting.measurable_obs B h)
    g hg hlaw H hH M 3 hcount
  filter_upwards [hgood] with z hz
  refine ⟨?_, hz.2⟩
  have hbins := Submission.Obl.k4_wide_velocity_lists_scalar_preparation.floor_mem_three
    hh hz.1
  exact Finset.mem_Icc.mp hbins

/-- Add any measurable base-region constraint to obtain a finite original
mass cap. The numerator is the same earlier density ceiling as above. -/
theorem original_hidden_window_mass_cap
    (μ ρ : Measure Incidence) (hρ : ρ ≤ μ) {B h : ℝ} (hh : 0 < h)
    (g : Observation → ENNReal) (hg : Measurable g)
    (hlaw : μ.map (observation B h) = (volume.prod Measure.count).withDensity g)
    (center : Base → ℝ) (hcenter : Measurable center) (M : ENNReal)
    (region : Set Base) (hregion : MeasurableSet region)
    (hgood : ∀ᵐ z ∂ρ, (observation B h z).1 ∈ region ∧
      |B * point z.1 z.2 3 - center (observation B h z).1| ≤ h ∧
        g (observation B h z) ≤ M) :
    ρ univ ≤ M * 3 * volume region := by
  have hcap := original_hidden_window_base_cap μ ρ hρ hh g hg hlaw
    center hcenter M (hgood.mono (fun _ h => h.2))
  have hO : Measurable (fun z : Incidence => (observation B h z).1) :=
    (Submission.Lib.K4ChartLifting.measurable_obs B h).fst
  have hmass : ρ univ = (ρ.map (fun z => (observation B h z).1)) region := by
    rw [Measure.map_apply hO hregion]
    apply measure_congr
    filter_upwards [hgood] with z hz
    simp only [mem_univ, mem_preimage, hz.1]
  rw [hmass]
  exact hcap region

/-- The frozen problem supplies the ORIGINAL coarse observation law in
every world. Any later source dominated by that weighted law has the displayed
coarse-window cap after imposing its actual original density ceiling. -/
theorem actual_original_hidden_window_mass_cap {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) (k : ℕ) (w : Fin (d.W k)) {r : ℝ}
    (hr : 0 ≤ r) (hrL : r ≤ d.L) (τ : ℝ)
    (ρ : Measure Incidence)
    (hρ : ρ ≤ ENNReal.ofReal (d.ω k w) • d.incidenceMeasure k w)
    (center : Base → ℝ) (hcenter : Measurable center)
    (region : Set Base) (hregion : MeasurableSet region)
    (hgood : ∀ᵐ z ∂ρ,
      (observation (d.B k w) (delta (d.N k) r) z).1 ∈ region ∧
      |d.B k w * point z.1 z.2 3 -
        center (observation (d.B k w) (delta (d.N k) r) z).1| ≤ delta (d.N k) r ∧
      d.g k w r (observation (d.B k w) (delta (d.N k) r) z) ≤
        ENNReal.ofReal (d.N k ^ (-d.f r + τ))) :
    ρ univ ≤ (ENNReal.ofReal (d.ω k w) *
      ENNReal.ofReal (d.N k ^ (-d.f r + τ))) * 3 * volume region := by
  let c := ENNReal.ofReal (d.ω k w)
  let O := observation (d.B k w) (delta (d.N k) r)
  have hO : Measurable O := Submission.Lib.K4ChartLifting.measurable_obs _ _
  have hg := hd.2.2.2.2.2.2.2.2.2.1 k w r hr hrL
  have hlaw₀ : (d.incidenceMeasure k w).map O =
      (volume.prod Measure.count).withDensity (d.g k w r) := hg.2
  have hlaw : (c • d.incidenceMeasure k w).map O =
      (volume.prod Measure.count).withDensity (fun o => c * d.g k w r o) := by
    rw [Measure.map_smul c hO.aemeasurable, hlaw₀]
    exact (withDensity_smul c hg.1).symm
  have hh : 0 < delta (d.N k) r := by
    unfold delta Submission.Obl.k4_quadratic_finite_greedy_cover.δ
    positivity
  apply original_hidden_window_mass_cap (c • d.incidenceMeasure k w) ρ hρ hh
    (fun o => c * d.g k w r o) (measurable_const.mul hg.1) hlaw
    center hcenter _ region hregion
  filter_upwards [hgood] with z hz
  exact ⟨hz.1, hz.2.1, mul_le_mul' le_rfl hz.2.2⟩

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
