-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/Diffeomorph.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Naturality.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.Diffeomorph
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Defs
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Defs
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Defs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/Diffeomorph.lean ======
section


set_option autoImplicit false

open scoped Manifold ContDiff

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {K : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {n : WithTop ℕ∞}

theorem mdifferentiableAt_comp_iff (Φ : N ≃ₘ^n⟮J, K⟯ P) (hn : n ≠ 0)
    {f : M → N} {x : M} :
    MDifferentiableAt I K (Φ ∘ f) x ↔ MDifferentiableAt I J f x := by
  constructor
  · intro h
    have hback := (Φ.symm.contMDiff.mdifferentiableAt hn).comp x h
    have heq : (Φ.symm : P → N) ∘ (Φ ∘ f) = f :=
      funext fun y => Φ.symm_apply_apply (f y)
    rw [heq] at hback
    exact hback
  · exact fun h => (Φ.contMDiff.mdifferentiableAt hn).comp x h

theorem mfderiv_comp (Φ : N ≃ₘ^n⟮J, K⟯ P) (hn : n ≠ 0)
    (f : M → N) (x : M) :
    mfderiv I K (Φ ∘ f) x =
      (mfderiv J K Φ (f x)).comp (mfderiv I J f x) := by
  by_cases hf : MDifferentiableAt I J f x
  · exact _root_.mfderiv_comp x (Φ.contMDiff.mdifferentiableAt hn) hf
  · have hcomp := mt (Φ.mdifferentiableAt_comp_iff hn).mp hf
    rw [mfderiv_zero_of_not_mdifferentiableAt hcomp,
      mfderiv_zero_of_not_mdifferentiableAt hf, ContinuousLinearMap.comp_zero]

end Diffeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/Diffeomorph.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Naturality.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle
open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature

universe uM uN uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : RealTimeInterval}

section Pullback

variable [SigmaCompactSpace M]
variable {N : Type uN} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space N]

theorem lDensity_pullback
    (S : SolutionOn (I := I) (M := N) D) (Φ : M ≃ₘ⟮I, I⟯ N)
    (T : Real) (alpha : Real → M) (s : Real) :
    lDensity (solutionOnPullback (I := I) S Φ) T alpha s =
      lDensity S T (fun r => Φ (alpha r)) s := by
  have hvel : lVelocity (I := I) (fun r => Φ (alpha r)) s =
      mfderiv I I Φ (alpha s) (lVelocity (I := I) alpha s) := by
    change (mfderiv 𝓘(Real, Real) I (Φ ∘ alpha) s) (1 : Real) = _
    rw [Φ.mfderiv_comp (by decide)]
    rfl
  unfold lDensity lSpeedSq
  rw [scalar_pullback (I := I) S Φ]
  rw [show (solutionOnPullback (I := I) S Φ).base.metric (T - s) =
      Diffeomorph.pullbackMetric (I := I) (S.base.metric (T - s)) Φ from rfl]
  rw [Diffeomorph.pullbackMetric_inner, hvel]

theorem lLength_pullback
    (S : SolutionOn (I := I) (M := N) D) (Φ : M ≃ₘ⟮I, I⟯ N)
    (T : Real) (alpha : Real → M) (a b : Real) :
    lLength (solutionOnPullback (I := I) S Φ) T alpha a b =
      lLength S T (fun r => Φ (alpha r)) a b := by
  unfold lLength
  apply intervalIntegral.integral_congr
  intro s _
  exact lDensity_pullback S Φ T alpha s

end Pullback

theorem lDensity_restrictOpen
    (S : SolutionOn (I := I) (M := M) D)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (T : Real) (gamma : Real → U) (s : Real) :
    lDensity (CheegerGromovCompactness.solutionOnRestrictOpen (I := I) S U) T gamma s =
      lDensity S T (fun r => (gamma r : M)) s := by
  have hvel : lVelocity (I := I) (fun r => (gamma r : M)) s =
      lVelocity (I := I) gamma s := by
    unfold lVelocity
    rw [mfderiv_subtypeVal_comp]
    rfl
  unfold lDensity lSpeedSq
  rw [CheegerGromovCompactness.scalar_restrictOpen]
  change Real.sqrt s *
      (S.scalar (T - s) (gamma s : M) +
        ((S.base.metric (T - s)).restrictOpen (I := I) U).inner
          (gamma s) (lVelocity (I := I) gamma s) (lVelocity (I := I) gamma s)) = _
  rw [SmoothRiemannianMetric.restrictOpen_inner, hvel]

theorem lLength_restrictOpen
    (S : SolutionOn (I := I) (M := M) D)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (T : Real) (gamma : Real → U) (a b : Real) :
    lLength (CheegerGromovCompactness.solutionOnRestrictOpen (I := I) S U) T gamma a b =
      lLength S T (fun s => (gamma s : M)) a b := by
  unfold lLength
  apply intervalIntegral.integral_congr
  intro s _
  exact lDensity_restrictOpen S U T gamma s

section CrossModel

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N]

theorem lDensity_pullback_cross
    (S : SolutionOn (I := J) (M := N) D) (Φ : M ≃ₘ⟮I, J⟯ N)
    (T : ℝ) (alpha : ℝ → M) (s : ℝ) :
    lDensity (S.pullback Φ) T alpha s =
      lDensity S T (fun r => Φ (alpha r)) s := by
  have hvel : lVelocity (I := J) (fun r => Φ (alpha r)) s =
      mfderiv I J Φ (alpha s) (lVelocity (I := I) alpha s) := by
    change (mfderiv 𝓘(ℝ, ℝ) J (Φ ∘ alpha) s) (1 : ℝ) = _
    rw [Φ.mfderiv_comp (by decide)]
    rfl
  unfold lDensity lSpeedSq
  rw [SolutionOn.pullback_scalar]
  rw [show (S.pullback Φ).base.metric (T - s) =
      Diffeomorph.pullbackMetricCross (S.base.metric (T - s)) Φ from rfl]
  rw [Diffeomorph.pullbackMetricCross_inner, hvel]

theorem lLength_pullback_cross
    (S : SolutionOn (I := J) (M := N) D) (Φ : M ≃ₘ⟮I, J⟯ N)
    (T : ℝ) (alpha : ℝ → M) (a b : ℝ) :
    lLength (S.pullback Φ) T alpha a b =
      lLength S T (fun r => Φ (alpha r)) a b := by
  unfold lLength
  apply intervalIntegral.integral_congr
  intro s _
  exact lDensity_pullback_cross S Φ T alpha s

end CrossModel

end DifferentialGeometry.PDE.RicciFlow.Perelman

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space M] [T2Space N]
  [BoundarylessManifold I M] [BoundarylessManifold J N]
  {D : RealTimeInterval}

theorem lRegularizedLagrangian_pullback
    (S : SolutionOn (I := J) (M := N) D) (Phi : M ≃ₘ⟮I, J⟯ N)
    (T : ℝ) (alpha : ℝ → M) (s : ℝ) :
    lRegularizedLagrangian (S.pullback Phi) T alpha s =
      lRegularizedLagrangian S T (Phi ∘ alpha) s := by
  have hvel : lVelocity (I := J) (Phi ∘ alpha) s =
      mfderiv I J Phi (alpha s) (lVelocity (I := I) alpha s) := by
    change (mfderiv 𝓘(ℝ, ℝ) J (Phi ∘ alpha) s) 1 = _
    rw [Phi.mfderiv_comp (by decide)]
    rfl
  simp only [lRegularizedLagrangian, SolutionOn.pullback_scalar, hvel]
  congr 1

theorem lRegularizedAction_pullback
    (S : SolutionOn (I := J) (M := N) D) (Phi : M ≃ₘ⟮I, J⟯ N)
    (T : ℝ) (alpha : ℝ → M) (a b : ℝ) :
    lRegularizedAction (S.pullback Phi) T alpha a b =
      lRegularizedAction S T (Phi ∘ alpha) a b := by
  unfold lRegularizedAction
  congr 1
  funext s
  exact lRegularizedLagrangian_pullback S Phi T alpha s

theorem lRegularizedCostC1_pullback
    (S : SolutionOn (I := J) (M := N) D) (Phi : M ≃ₘ⟮I, J⟯ N)
    (T a b : ℝ) (x y : M) :
    lRegularizedCostC1 (S.pullback Phi) T a b x y =
      lRegularizedCostC1 S T a b (Phi x) (Phi y) := by
  unfold lRegularizedCostC1
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨alpha, halpha, hstart, hend, hact⟩
    refine ⟨Phi ∘ alpha, (Phi.contMDiff.of_le (by simp)).comp halpha, ?_, ?_, ?_⟩
    · exact congrArg Phi hstart
    · exact congrArg Phi hend
    · rw [← lRegularizedAction_pullback S Phi]
      exact hact
  · rintro ⟨alpha, halpha, hstart, hend, hact⟩
    refine ⟨Phi.symm ∘ alpha, (Phi.symm.contMDiff.of_le (by simp)).comp halpha, ?_, ?_, ?_⟩
    · simpa only [Function.comp_apply, Phi.symm_apply_apply] using congrArg Phi.symm hstart
    · simpa only [Function.comp_apply, Phi.symm_apply_apply] using congrArg Phi.symm hend
    · rw [lRegularizedAction_pullback S Phi]
      have heq : Phi ∘ (Phi.symm ∘ alpha) = alpha := by
        funext s
        exact Phi.apply_symm_apply (alpha s)
      rw [heq]
      exact hact

theorem lCost_pullback
    (S : SolutionOn (I := J) (M := N) D) (Phi : M ≃ₘ⟮I, J⟯ N)
    (T : ℝ) (x y : M) (tau : ℝ) :
    lCost (S.pullback Phi) T x y tau = lCost S T (Phi x) (Phi y) tau := by
  have hlength (alpha : ℝ → M) (a b : ℝ) :
      lLength (S.pullback Phi) T alpha a b =
        lLength S T (Phi ∘ alpha) a b := by
    unfold lLength
    congr 1
    funext s
    have hvel : lVelocity (I := J) (Phi ∘ alpha) s =
        mfderiv I J Phi (alpha s) (lVelocity (I := I) alpha s) := by
      change (mfderiv 𝓘(ℝ, ℝ) J (Phi ∘ alpha) s) 1 = _
      rw [Phi.mfderiv_comp (by decide)]
      rfl
    simp only [lDensity, lSpeedSq, SolutionOn.pullback_scalar, hvel]
    congr 2
  unfold lCost
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨alpha, halpha, hstart, hend, hact⟩
    refine ⟨Phi ∘ alpha, (Phi.contMDiff.of_le (by simp)).comp halpha, ?_, ?_, ?_⟩
    · exact congrArg Phi hstart
    · exact congrArg Phi hend
    · rw [show squareRootReparametrization (Phi ∘ alpha) =
        Phi ∘ squareRootReparametrization alpha from rfl, ← hlength]
      exact hact
  · rintro ⟨alpha, halpha, hstart, hend, hact⟩
    refine ⟨Phi.symm ∘ alpha, (Phi.symm.contMDiff.of_le (by simp)).comp halpha, ?_, ?_, ?_⟩
    · simpa only [Function.comp_apply, Phi.symm_apply_apply] using congrArg Phi.symm hstart
    · simpa only [Function.comp_apply, Phi.symm_apply_apply] using congrArg Phi.symm hend
    · rw [hlength]
      have heq : Phi ∘ squareRootReparametrization (Phi.symm ∘ alpha) =
          squareRootReparametrization alpha := by
        funext s
        exact Phi.apply_symm_apply _
      rw [heq]
      exact hact

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Naturality.lean ======
