import Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay.Trajectory
import Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay.LiftCharts

/-! # Covering transport with the analytic estimate as an explicit input -/

open Bundle
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

section Principle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The analytic statement needed on the source of a covering. -/
def DecayPrinciple : Prop :=
  ∀ (g : RiemannianMetric (TangentSpace I : M → Type _)),
    Module.finrank ℝ E = 2 → SmoothMetric g →
    ∀ (c : CovariantDerivative I E (TangentSpace I : M → Type _)),
      c.ContMDiffCovariantDerivative ∞ → c.torsion = 0 →
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk g) c →
      ∀ (v : M → ℝ) (k : ℝ), ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ v → 0 < k →
        PoissonEquation g c v k →
        ∃ A r : ℝ, 0 < r ∧ ∀ T : WithTop ℝ, 0 < T → ∀ w : ℝ → M → ℝ,
          Trajectory g c k T w → ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T →
            ∀ x d, HasDerivAt (fun s => w s x) d t → -(A * Real.exp (-(r * t))) ≤ d

end Principle

section Smooth

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [J.Boundaryless] [T2Space N] [CompactSpace N] [SimplyConnectedSpace N]

/-- The transfer is independent of how the analytic estimate upstairs was proved. -/
theorem decayPrinciple_of_smooth_cover (p : N → M)
    (hp : IsLocalDiffeomorph J I ∞ p) (hsurj : Function.Surjective p)
    (hdecay : DecayPrinciple J N) : DecayPrinciple I M := by
  intro g hdim hg c hc htor hmet v k hv hk hP
  classical
  let y₀ : N := Classical.arbitrary N
  have hdimN : Module.finrank ℝ F = 2 :=
    (hp.mfderivToContinuousLinearEquiv (by simp) y₀).toLinearEquiv.finrank_eq.trans hdim
  let : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let : c.ContMDiffCovariantDerivative ∞ := hc
  let gN := pullbackMetric g hp
  have hgN : SmoothMetric gN := contMDiff_pullbackMetric g hg hp
  have hiso : ∀ y (u v : TangentSpace J y),
      gN.inner y u v = g.inner (p y) (mfderiv J I p y u) (mfderiv J I p y v) :=
    pullbackMetric_inner g hp
  obtain ⟨cN, R, hcN, htorN, hmetN, _⟩ := exists_connection_curvature gN hgN
  let : cN.ContMDiffCovariantDerivative ∞ := hcN
  have hPN : PoissonEquation gN cN (v ∘ p) k :=
    poisson_lift hp g hg gN hgN hiso c cN htor htorN hmet hmetN hv hP
  apply uniform_decay_of_surjective_lift p hsurj (Trajectory g c k) (Trajectory gN cN k)
    (fun T w hw => trajectory_lift hp g hg gN hgN hiso c cN htor htorN hmet hmetN hw)
  exact hdecay gN hdimN hgN cN hcN htorN hmetN (v ∘ p) k (hv.comp hp.contMDiff) hk hPN

end Smooth

section Topological

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [SimplyConnectedSpace N]

/-- Only a topological local homeomorphism is needed when the source estimate
is available for every lifted smooth structure. -/
theorem decayPrinciple_of_topological_cover (p : N → M)
    (hp : IsLocalHomeomorph p) (hsurj : Function.Surjective p)
    (hdecay : ∀ [ChartedSpace H N] [IsManifold I ∞ N], DecayPrinciple I N) :
    DecayPrinciple I M := by
  letI := liftedChartedSpace (H := H) hp
  letI : IsManifold I ∞ N := lifted_isManifold hp
  exact decayPrinciple_of_smooth_cover p (lifted_isLocalDiffeomorph hp) hsurj hdecay

end Topological

end Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay
