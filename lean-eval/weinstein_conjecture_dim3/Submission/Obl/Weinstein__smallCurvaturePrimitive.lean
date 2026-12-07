import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Obl.Weinstein__smallCurvaturePrimitive.Refinement
import Submission.Obl.Weinstein__smallCurvaturePrimitive.ConvexPatches
set_option linter.unusedVariables false

/-! # A uniformly small primitive on a compact three-manifold

Average segment gauges on each unit box. Compare their residuals through the chart
transitions, then patch them using a smooth partition of unity and a finite refinement
by convex coordinate balls. All three constants depend only on the chosen cover.
-/

open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__smallCurvaturePrimitive
open Set Metric
open scoped Manifold ContDiff

theorem Submission.Weinstein.smallCurvaturePrimitive : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] (c : Submission.Lib.ContactMonopole.BoxCover I M), ∃ D : ℝ, 0 < D ∧ ∀ (F : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (B J : ℝ), 1 ≤ B → 1 ≤ J → (∃ P : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _, LeanEval.Geometry.WeinsteinConjecture3DProblem.IsExteriorDerivative I P F) → Submission.Lib.ContactMonopole.CurvatureBounds I c F B J → ∃ P : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _, LeanEval.Geometry.WeinsteinConjecture3DProblem.IsExteriorDerivative I P F ∧ Submission.Lib.ContactMonopole.PrimitiveBound I c P (D * B ^ (2 / 3 : ℝ) * J ^ (1 / 3 : ℝ)) := by
  classical
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ c
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (region c) (region_open c) (fun x _ ↦ mem_iUnion.mpr (c.covers x))
  obtain ⟨t, hcover⟩ := finite_patches c ρ hρ
  obtain ⟨K, hK, hpatch⟩ := primitive_of_convex_patches c ρ hρ
    (fun k : ↥t ↦ k.val.idx) (fun k ↦ ball k.val.center k.val.radius)
    (fun _ ↦ convex_ball ..) (fun _ ↦ isOpen_ball) (fun k ↦ k.val.inside)
    hcover (fun k ↦ k.val.active) (fun k ↦ k.val.active_of_ne_zero) (fun k ↦ k.val.domain)
  obtain ⟨T, hT, hcross⟩ := cross_chart_residual c
  obtain ⟨C, hC, hgauge⟩ := exists_chart_gauges c
  refine ⟨K*T*C, by positivity, ?_⟩
  intro F B J hB hJ ⟨P, hPF⟩ hbounds
  obtain ⟨g, hg, hres⟩ := hgauge P F B J (zero_lt_one.trans_le hB) (zero_lt_one.trans_le hJ)
    hPF hbounds
  have hres' := hcross P g _ hg hres
  obtain ⟨Q, hQ, hbound⟩ := hpatch P F g _ (by positivity) hPF hg hres'
  exact ⟨Q, hQ, by simpa only [mul_assoc] using hbound⟩
