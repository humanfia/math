import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FramedHeatColumns
import Submission.Lib.FramedMonopole
import Submission.Lib.MonopoleVortices
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.ResidualBound

/-! # The uniform Gaussian heat residual of the localized abelian kernel -/

theorem Submission.Weinstein.localizedMagneticHeatResidual : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c) (B J : ℝ), 0 ≤ B → 0 ≤ J → ∃ (L : Submission.Lib.FramedHeatColumns.Localization g.frame c) (K : ℝ), 0 ≤ K ∧ ∀ (r : ℝ) (P : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (F : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (s : ℝ), 1 ≤ r → s ∈ Set.Icc (0 : ℝ) 1 → LeanEval.Geometry.WeinsteinConjecture3DProblem.IsExteriorDerivative I P F → (∀ (x : M) (j : Fin 3), |g.frame.magnetic F x j| ≤ B * r) → (∀ (i : Fin c.size) (j : Fin 3) (x : Submission.Lib.MonopoleVortices.BoxSpace), x ∈ Submission.Lib.MonopoleVortices.box → ‖fderiv ℝ (fun y => g.frame.magnetic F (c.chart i y) j) x‖ ≤ J * r * Real.sqrt r) → Submission.Lib.FramedHeatColumns.ResidualBound L ⟨fun x => s • P x, P.contMDiff.const_smul_section⟩ ⟨fun x => s • F x, F.contMDiff.const_smul_section⟩ r K := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a c g B J hB hJ
  exact Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.exists_localized_residual c g.frame hB hJ
