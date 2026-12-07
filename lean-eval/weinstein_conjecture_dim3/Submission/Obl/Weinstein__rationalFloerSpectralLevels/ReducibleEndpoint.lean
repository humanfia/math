import Submission.Obl.Weinstein__rationalFloerSpectralLevels.ReducibleData
import Submission.Obl.Weinstein__chargeBoundInFixedGrading.BoundedPotential
import Submission.Obl.Weinstein__chargeBoundInFixedGrading.GaugeTransport

/-! A grading-preserving normalization and the endpoint rank bound on the reducible locus. -/

noncomputable section

namespace Submission.Obl.Weinstein__rationalFloerSpectralLevels

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__hessianSpectralWindows (frameExterior_derivative)
open Submission.Obl.Weinstein__chargeBoundInFixedGrading
  (bounded_potential_of_magnetic zero_spinor_grading_of_gauge)
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c)

/-- The same constants work for every flat holonomy and every certified
reducible grade. The potential may be changed by a gauge of nonzero winding. -/
theorem reducible_gauge_and_endpoint_band (h : OneForm I (M := M)) :
    ∃ U B J A D T : ℝ, 0 ≤ U ∧ 0 ≤ B ∧ 0 ≤ J ∧ 0 < A ∧ 0 ≤ D ∧
      ∀ r (u : Configuration I M) (j : ℤ), T ≤ r → 1 ≤ r →
      Solves g h r u → u.spinor = 0 → HasGrading g r u j →
      (windowRank g r u 1 1 : ℝ) ≤ D*r^(3/2:ℝ) ∧
      ∃ P : OneForm I (M := M), IsExteriorDerivative I P u.curvature ∧ PrimitiveBound I c P (U*r) ∧
        (∀ x l, |g.frame.magnetic u.curvature x l| ≤ B*r) ∧
        (∀ i l x, x ∈ box → ‖fderiv ℝ (fun y => g.frame.magnetic u.curvature (c.chart i y) l) x‖
          ≤ J*r*Real.sqrt r) ∧ A*r^2 ≤ pairing g P u.curvature ∧ HasGrading g r ⟨P,u.curvature,0⟩ j := by
  obtain ⟨B,_,hB,_,hF⟩ := reducible_magnetic_bounds g h
  obtain ⟨U,hU,hgauge⟩ := bounded_potential_of_magnetic c g.frame hB
  apply reducible_data_of_normalization g h (frameExterior_derivative g.frame a) hU
  intro r u j hr hu hz hj
  obtain ⟨P,z,hzP,hPF,hP⟩ := hgauge r u.potential u.curvature hr hu.2.1 (hF r u hr hu hz).1
  have hj₀ : HasGrading g r ⟨u.potential,u.curvature,0⟩ j := by
    rw [← hz]
    exact hj
  exact ⟨P,hPF,hP,zero_spinor_grading_of_gauge g r hzP hj₀⟩

end Submission.Obl.Weinstein__rationalFloerSpectralLevels
