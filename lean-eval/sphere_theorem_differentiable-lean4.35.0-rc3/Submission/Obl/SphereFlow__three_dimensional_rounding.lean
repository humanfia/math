import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__connected_three_dimensional_rounding
import Submission.Obl.SphereFlow__connected_rounding_assembly
import Submission.Obl.SphereFlow__sectional_gram_identity
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.three_dimensional_rounding`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__three_dimensional_rounding`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__three_dimensional_rounding/`
belong to this obligation.
-/

open Bundle
open scoped Manifold ContDiff Topology

theorem Submission.SphereFlow.three_dimensional_rounding : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 3 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → 0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)) → ∃ (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (cov' : CovariantDerivative I E (TangentSpace I : M → Type _)) (κ : M → ℝ), (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => g.inner x (X x) (Y x))) ∧ cov'.torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g) cov' ∧ IsLocallyConstant κ ∧ (∀ x : M, 0 < κ x) ∧ (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g.inner x (LeanEval.Geometry.SphereTheorem.curv cov' X Y Y x) (X x) = κ x * (g.inner x (X x) (X x) * g.inner x (Y x) (Y x) - (g.inner x (X x) (Y x)) ^ 2)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ g₀ hdim hg₀ cov hcov htor hmet hpos
  obtain ⟨g, cov', κ, hg, hcov', htor', hmet', hκ, hκpos, hsec⟩ :=
    Submission.SphereFlow.connected_rounding_assembly (I := I) (M := M)
      (fun s _ _ _ _ g₀ hs cov hcov htor hmet hpos =>
        Submission.SphereFlow.connected_three_dimensional_rounding
          g₀ hdim hs cov hcov htor hmet hpos)
      g₀ hg₀ cov hcov htor hmet hpos
  have hgram := Submission.SphereFlow.sectional_gram_identity
    g hg cov' κ hcov' htor' hmet' hsec
  letI : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  refine ⟨g, cov', κ, ?_, htor', hmet', hκ, hκpos, hgram⟩
  intro X Y hX hY
  have hinner : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞
      (fun x : M => inner ℝ (X x) (Y x)) := ContMDiff.inner_bundle hX hY
  exact hinner
