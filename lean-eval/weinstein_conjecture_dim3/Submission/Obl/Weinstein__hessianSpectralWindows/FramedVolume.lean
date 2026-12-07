-- Adapted from this LOT tree, o008/x0023 at cdadef8, FramedVolume.lean.
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__hessianSpectralWindows.ChartMeasure
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedVolume

/-! # Volume density of an orthonormal framing in smooth flow boxes -/

namespace Submission.Obl.Weinstein__hessianSpectralWindows

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Set Metric MeasureTheory Filter
open scoped Manifold ContDiff NNReal ENNReal Topology

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {e : OpenPartialHomeomorph BoxSpace M}

set_option linter.style.nameCheck false in
export Submission.Obl.Weinstein__framedPrimitivePairing (frame_boxDensity_pos)

private theorem frame_model_finite (f : Frame I M) (x : M) : FiniteDimensional ℝ E := by
  let T : (Fin 3 → ℝ) →ₗ[ℝ] TangentSpace I x := ∑ j, (LinearMap.proj j).smulRight (f.vec j x)
  apply FiniteDimensional.of_surjective T
  intro v
  refine ⟨fun j => f.covec j x v, ?_⟩
  simpa [T, LinearMap.smulRight_apply] using f.expand x v

theorem frame_boxDensity_continuousOn (f : Frame I M) (he : SmoothChart I e) :
    ContinuousOn (f.boxDensity e) (closedBall (0 : BoxSpace) 2) := by
  let := frame_model_finite f (e 0)
  exact Submission.Obl.Weinstein__framedPrimitivePairing.frame_boxDensity_continuousOn f he

theorem frame_boxDensity_bounds (f : Frame I M) (he : SmoothChart I e) :
    ∃ l u : ℝ, 0 < l ∧ ∀ p ∈ box, l ≤ f.boxDensity e p ∧ f.boxDensity e p ≤ u := by
  let := frame_model_finite f (e 0)
  exact Submission.Obl.Weinstein__framedPrimitivePairing.frame_boxDensity_bounds f he

variable [MeasurableSpace M] [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c)

theorem framed_volume_in_chart (i : Fin c.size) :
    ∃ L U : ℝ≥0,
      chartVolume (c.chart i) ≤ (L : ℝ≥0∞) • g.vol.restrict (c.chart i '' box) ∧
        g.vol.restrict (c.chart i '' box) ≤ (U : ℝ≥0∞) • chartVolume (c.chart i) := by
  let := frame_model_finite g.frame (c.chart i 0)
  exact Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_in_chart g i

theorem framed_volume_finite : IsFiniteMeasure g.vol := by
  cases isEmpty_or_nonempty M with
  | inl h => infer_instance
  | inr h =>
    let := frame_model_finite g.frame (Classical.choice h)
    exact Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g

theorem coverVolume_le_framed_volume : ∃ D : ℝ≥0, coverVolume c ≤ (D : ℝ≥0∞) • g.vol := by
  cases isEmpty_or_nonempty M with
  | inl h => exact ⟨0, (Subsingleton.elim _ _).le⟩
  | inr h =>
    let := frame_model_finite g.frame (Classical.choice h)
    exact Submission.Obl.Weinstein__framedPrimitivePairing.coverVolume_le_framed_volume g

/-- Any smooth chart has bounded upper density with respect to the adapted volume. -/
theorem chartVolume_le_framed_volume [T2Space M] (he : SmoothChart I e) :
    ∃ J : ℝ≥0, chartVolume e ≤ (J : ℝ≥0∞) • g.vol := by
  obtain ⟨D, hD⟩ := coverVolume_le_framed_volume g
  obtain ⟨J, hJ⟩ := chartVolume_le_smul_coverVolume c he
  refine ⟨J * D, ?_⟩
  calc
    chartVolume e ≤ (J : ℝ≥0∞) • ((D : ℝ≥0∞) • g.vol) :=
      hJ.trans (_root_.smul_le_smul_left (J : ℝ≥0∞) hD)
    _ = _ := by rw [smul_smul, ENNReal.coe_mul]

end

end Submission.Obl.Weinstein__hessianSpectralWindows
