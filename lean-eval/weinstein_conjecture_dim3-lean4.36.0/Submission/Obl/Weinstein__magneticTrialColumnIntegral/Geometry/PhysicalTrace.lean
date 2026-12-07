-- Adapted from this LOT tree, o047/x0095 at 8e8414f, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/PhysicalTrace.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/PhysicalTrace.lean.
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry.PhysicalColumns
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry.GaussianMass
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry.SpinTrace
import Submission.Obl.Weinstein__hessianSpectralWindows.UnitaryGauge

/-! # The trace of the physical heat columns with a cutoff and a chart density -/

namespace Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.MonopoleVortices MeasureTheory NavierStokesR3.Comparison
open scoped Manifold ContDiff

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M]

/-- A potential insertion on the source spin fiber. The phase in the
physical columns cancels for every output point. -/
theorem physical_column_insertion (f : Frame I M) (e : BoxSpace → M)
    (P : OneForm I (M := M)) (F : TwoForm I (M := M)) (p : BoxSpace)
    (a : Fin 3 → ℝ) (t : ℝ) (z : HeatSpace) :
    ∑ j, realPair (physicalColumn f e P F p (spinCliffImag a (realSpinAxis j)) t z)
      (physicalColumn f e P F p (realSpinAxis j) t z) =
      (8*t*∑ i, a i*f.magnetic F (e p) i) * heatKernel t z ^ 2 := by
  let χ := Submission.Lib.RadialGauge.lineIntegral (normalizedPotential f e P p) 0
  have hphase : inverseRadialPhase χ z * star (inverseRadialPhase χ z) = 1 := by
    rw [Complex.star_def,Complex.mul_conj',inverseRadialPhase_norm]
    norm_num
  have hscale (q : ℝ) (u v : Spinor) : realPair (q • u) (q • v) = q*(q*realPair u v) := by
    simp only [← spinPair_value,map_smul,smul_apply,smul_eq_mul]
  simp only [physicalColumn, show Submission.Lib.RadialGauge.lineIntegral (normalizedPotential f e P p) 0 = χ from rfl,
    Submission.Obl.Weinstein__hessianSpectralWindows.realPair_unit_phase hphase, trialColumn,
    hscale,← Finset.mul_sum,realSpinAxis_magnetic_trace]
  ring

/-- The integrated real insertion at the center of the chart. Here w is
the square of the cutoff times the normalized Riemannian volume density. -/
theorem physical_column_insertion_integral (f : Frame I M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : BoxSpace → M) (P : OneForm I (M := M))
      (F : TwoForm I (M := M)) (p : BoxSpace) (a : Fin 3 → ℝ) {t K : ℝ},
      0 < t → 0 ≤ K → ∀ (w : HeatSpace → ℝ), AEStronglyMeasurable w volume →
      (∀ z, |w z - 1| ≤ K*‖z‖) →
      let B := 8*t*∑ i, a i*f.magnetic F (e p) i
      |(∫ z, w z * ∑ j, realPair
        (physicalColumn f e P F p (spinCliffImag a (realSpinAxis j)) t z)
        (physicalColumn f e P F p (realSpinAxis j) t z)) - B*(8*Real.pi*t)^(-(3/2 : ℝ))| ≤
        |B| * (C*K*Real.sqrt t*(8*Real.pi*t)^(-(3/2 : ℝ))) := by
  obtain ⟨C,hC,h⟩ := gaussian_sq_weight_error
  refine ⟨C,hC,?_⟩
  intro e P F p a t K ht hK w hw hdev B
  simp_rw [physical_column_insertion]
  change |(∫ z, w z * (B*heatKernel t z^2)) - _| ≤ _
  simp_rw [show ∀ z, w z * (B*heatKernel t z^2) = B*(w z * heatKernel t z^2) by intro z; ring]
  rw [integral_const_mul,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h ht hK w hw hdev) (abs_nonneg B)

end
end Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry
