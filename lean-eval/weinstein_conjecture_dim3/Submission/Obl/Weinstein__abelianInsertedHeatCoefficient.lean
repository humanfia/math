-- Final coefficient estimate adapted from this LOT tree, o047/x0094 at ae8b844.
import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FramedHeatTrace
import Submission.Lib.FramedMonopole
import Submission.Lib.MonopoleVortices
import Submission.Lib.FramedHeatColumns
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry.ResidualBound
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace.PhysicalComparison
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace.FrozenTrial
set_option linter.unusedVariables false

/-! # The magnetic coefficient of the normalized inserted heat trace -/

theorem Submission.Weinstein.abelianInsertedHeatCoefficient : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c) (U B J A : ℝ), 0 ≤ U → 0 ≤ B → 0 ≤ J → 0 ≤ A → ∃ T d C : ℝ, d ≠ 0 ∧ 0 ≤ C ∧ ∀ (r : ℝ) (P : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (F : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (s : ℝ) (m : Submission.Lib.FramedHeatTrace.Modes g r ⟨P, F, 0⟩ s), T ≤ r → 1 ≤ r → s ∈ Set.Icc (0 : ℝ) 1 → LeanEval.Geometry.WeinsteinConjecture3DProblem.IsExteriorDerivative I P F → Submission.Lib.ContactMonopole.PrimitiveBound I c P (U * r) → (∀ (x : M) (j : Fin 3), |g.frame.magnetic F x j| ≤ B * r) → (∀ (i : Fin c.size) (j : Fin 3) (x : Submission.Lib.MonopoleVortices.BoxSpace), x ∈ Submission.Lib.MonopoleVortices.box → ‖fderiv ℝ (fun y => g.frame.magnetic F (c.chart i y) j) x‖ ≤ J * r * Real.sqrt r) → (Summable (fun i => Real.exp (-((m.ev i / (r ^ (3 / 5 : ℝ))) ^ 2) / 4)) ∧ (∑' i, Real.exp (-((m.ev i / (r ^ (3 / 5 : ℝ))) ^ 2) / 4)) ≤ A * r ^ (9 / 5 : ℝ)) → |Submission.Lib.FramedHeatTrace.Modes.insertedTrace m P (r ^ (3 / 5 : ℝ)) - d * s * Submission.Lib.FramedMonopole.pairing g P F| ≤ C * r ^ (19 / 10 : ℝ) := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a c g U B J A hU hB hJ hA
  obtain ⟨L, K, hK, hdefect⟩ :=
    Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry.exists_localized_residual c g.frame hB hJ
  obtain ⟨C₁, hC₁, htrace⟩ :=
    Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace.magnetic_trace_comparison g L U A K hU hA hK
  obtain ⟨C₂, hC₂, hintegral⟩ :=
    Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace.magnetic_trial_bound g L U B hU hB
  refine ⟨1, (2 * Real.pi ^ 2)⁻¹, C₁ + C₂, by positivity, add_nonneg hC₁ hC₂, ?_⟩
  intro r P F s m _ hr hs hPF hP hF hdF hmass
  have hres := hdefect r P F s hr hs hPF hF hdF
  have h₁ := htrace r P F s m hr hs hP hres hmass
  have h₂ := hintegral r P F s hr hs hP hF
  have hscale : C₂ * r ^ (7 / 5 : ℝ) ≤ C₂ * r ^ (19 / 10 : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by norm_num)) hC₂
  calc
    _ ≤ _ := abs_sub_le _ (Submission.Lib.FramedHeatColumns.trialTrace g L
      ⟨fun x => s • P x, P.contMDiff.const_smul_section⟩
      ⟨fun x => s • F x, F.contMDiff.const_smul_section⟩ P (r ^ (3 / 5 : ℝ))) _
    _ ≤ C₁ * r ^ (19 / 10 : ℝ) + C₂ * r ^ (19 / 10 : ℝ) :=
      add_le_add h₁ (h₂.trans hscale)
    _ = _ := (add_mul _ _ _).symm
