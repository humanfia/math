import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.FinitePinching
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.Normalization

open Set Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The canonical finite-time sectional profile which remains to be derived
from quantitative power pinching. -/
def CanonicalExtinctionProfile (T : ℝ)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  ∃ P σ : ℝ, 0 < P ∧ 0 < σ ∧
    ∀ s ∈ Ico (0 : ℝ) T, ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x : M, (g s).inner x (X x) (X x) = 1 → (g s).inner x (Y x) (Y x) = 1 →
      (g s).inner x (X x) (Y x) = 0 →
      |(T - s) * (g s).inner x (LeanEval.Geometry.SphereTheorem.curv (D s) X Y Y x)
        (X x) - 1 / (2 * ((Module.finrank ℝ E : ℝ) - 1))| ≤ P * (T - s) ^ σ

/-- The remaining geometric implication, stated as a proposition. This definition
asserts no theorem: it is an explicit hypothesis of the reduction below. -/
def ProfileOfPowerPinching (ε : ℝ) : Prop :=
  ∀ (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
    0 < T → Flow I M (T : WithTop ℝ) g D R →
    (∀ (L' : WithTop ℝ) (g' : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (D' : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R' : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
      (T : WithTop ℝ) < L' → Flow I M L' g' D' R' →
      (∀ t ∈ Dom (T : WithTop ℝ), g' t = g t) → False) →
    (∀ t ∈ Ico 0 T, ∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X i x))) →
      ∀ x : M, (∀ i j, (g t).inner x (X i x) (X j x) = if i = j then 1 else 0) →
      frameCurvatureArray (g t) (D t) X x ∈ powerPinchingSet (Module.finrank ℝ E) ε) →
    CanonicalExtinctionProfile T g D

/-- The frozen normalized-flow conclusion follows once the canonical profile
is supplied for finite maximal flows in the power-pinching region. -/
theorem normalized_curvature_decay_of_profile (hn : 3 ≤ Module.finrank ℝ E) {ε : ℝ}
    (hε : 0 < ε) (hsmall : 10 * (Module.finrank ℝ E : ℝ) ^ 6 * ε < 1)
    (hprofile : ProfileOfPowerPinching (I := I) (M := M) ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ (h : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (A : CovariantDerivative I E (TangentSpace I : M → Type _)), (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun x : M => h.inner x (X x) (Y x))) → A.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk h) A → (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x : M, h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 → h.inner x (X x) (Y x) = 0 → |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - 1| ≤ η) → ∃ (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (ρ : ℝ → ℝ) (κ C μ : ℝ), g 0 = h ∧ 0 < κ ∧ 0 < C ∧ 0 < μ ∧ ContDiffOn ℝ (⊤ : ℕ∞) ρ (Set.Ici (0 : ℝ)) ∧ (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (Set.Ici (0 : ℝ) ×ˢ Set.univ)) ∧ (∀ t ∈ Set.Ici (0 : ℝ), CovariantDerivative.ContMDiffCovariantDerivative (D t) (⊤ : ℕ∞) ∧ (D t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (D t)) ∧ (∀ t ∈ Set.Ici (0 : ℝ), ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (e i x))) → ∀ x : M, (∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) → HasDerivWithinAt (fun s : ℝ => (g s).inner x (X x) (Y x)) (-2 * (∑ i, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x)) + 2 * ρ t * (g t).inner x (X x) (Y x)) (Set.Ici (0 : ℝ)) t) ∧ (∀ t ∈ Set.Ici (0 : ℝ), |ρ t - ((Module.finrank ℝ E : ℝ) - 1) * κ| ≤ C * Real.exp (-μ * t)) ∧ (∀ t ∈ Set.Ici (0 : ℝ), ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x : M, (g t).inner x (X x) (X x) = 1 → (g t).inner x (Y x) (Y x) = 1 → (g t).inner x (X x) (Y x) = 0 → |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) X Y Y x) (X x) - κ| ≤ C * Real.exp (-μ * t)) := by
  obtain ⟨η, hη, hη₁, hflow⟩ := near_round_finite_power_pinching (I := I) (M := M) hn hε hsmall
  refine ⟨η, hη, hη₁, fun h A hsm htor hmet hsec => ?_⟩
  obtain ⟨T, g, D, R, hT, hg₀, hF, hmax, hpinch⟩ := hflow h A hsm htor hmet hsec
  obtain ⟨P, σ, hP, hσ, hK⟩ := hprofile T g D R hT hF hmax hpinch
  obtain ⟨gN, DN, ρ, κ, C, μ, hgN₀, hrest⟩ :=
    exponential_normalization hn T g D R hT hF P σ hP hσ hK
  exact ⟨gN, DN, ρ, κ, C, μ, hgN₀.trans hg₀, hrest⟩

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
