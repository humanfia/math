-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/ResidualBound.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.SharedColumns
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.PhysicalResidual
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianCoercivity

/-! # Uniform residual bound along the abelian connection path -/

noncomputable section
namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedWeitzenbock Submission.Obl.Weinstein__smallCurvaturePrimitive
open Set
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

local instance : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))

theorem exists_localized_residual (c : BoxCover I M) (f : Frame I M)
    {B J : ℝ} (hB : 0 ≤ B) (hJ : 0 ≤ J) :
    ∃ (L : Submission.Lib.FramedHeatColumns.Localization f c) (C : ℝ), 0 ≤ C ∧
    ∀ (r : ℝ) (P : OneForm I (M := M)) (F : TwoForm I (M := M)) (s : ℝ),
      1 ≤ r → s ∈ Icc 0 1 → IsExteriorDerivative I P F →
      (∀ x j, |f.magnetic F x j| ≤ B*r) →
      (∀ i j p, p ∈ box → ‖fderiv ℝ (fun y => f.magnetic F (c.chart i y) j) p‖ ≤ J*r*Real.sqrt r) →
      Submission.Lib.FramedHeatColumns.ResidualBound L (s • P) (s • F) r C := by
  obtain ⟨l,C,hl,hC,hest⟩ := exists_physical_residual c f hB hJ
  refine ⟨l.toLocalization hl,C,hC,?_⟩
  intro r P F s hr hs hPF hmag hd
  have hmag' x j : |f.magnetic (s • F) x j| ≤ B*r := by
    change |s * f.magnetic F x j| ≤ _
    rw [abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hmag x j)
  have hd' i j p (hp : p ∈ box) :
      ‖fderiv ℝ (fun y => f.magnetic (s • F) (c.chart i y) j) p‖ ≤ J*r*Real.sqrt r := by
    let b (y : BoxSpace) := f.magnetic F (c.chart i y) j
    change ‖fderiv ℝ (s • b) p‖ ≤ _
    rw [fderiv_const_smul_field,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hd i j p hp)
  exact hest r (s • P) (s • F) hr
    (Submission.Obl.Weinstein__hessianSpectralWindows.HessianGradient.exterior_smul hPF s) hmag' hd'

end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
