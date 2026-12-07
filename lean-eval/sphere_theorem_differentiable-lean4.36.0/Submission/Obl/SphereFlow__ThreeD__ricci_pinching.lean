import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.Steps
import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.Pinch
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.ThreeD.ricci_pinching`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__ThreeD__ricci_pinching`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__ThreeD__ricci_pinching/`
belong to this obligation.
-/

theorem Submission.SphereFlow.ThreeD.ricci_pinching : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), Module.finrank ℝ E = 3 → 0 < T → (∀ x (v : TangentSpace I x), v ≠ 0 → 0 < LinearMap.trace ℝ E (((R 0 x).flip v).flip v)) → ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod (Set.Ico 0 T) Set.univ) → (∀ t ∈ Set.Ico 0 T, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Set.Ico 0 T) t)) → ∃ ε δ C : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ t ∈ Set.Ico 0 T, ∀ x (v w : TangentSpace I x), (v ≠ 0 → 0 < LinearMap.trace ℝ E (((R t x).flip v).flip v)) ∧ ((g t).inner x v v = 1 → (g t).inner x w w = 1 → ε * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤ LinearMap.trace ℝ E (((R t x).flip v).flip v) ∧ |LinearMap.trace ℝ E (((R t x).flip v).flip v) - LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤ C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ T g c R hdim hT hpos hsm hflow
  have hF : Submission.Obl.SphereFlow__ThreeD__ricci_pinching.FlowHyp T g c R :=
    ⟨hT, hsm, hflow⟩
  let b : Module.Basis (Fin 3) ℝ E := Module.finBasisOfFinrankEq ℝ E hdim
  obtain ⟨m, hm, hS⟩ := Submission.Obl.SphereFlow__ThreeD__ricci_pinching.scal_pos b hF hpos
  obtain ⟨ε, hε, hε3, hcone⟩ :=
    Submission.Obl.SphereFlow__ThreeD__ricci_pinching.cone_preserved b hF hpos
  obtain ⟨C₀, hC₀, hpinch⟩ := Submission.Obl.SphereFlow__ThreeD__ricci_pinching.pinching_bound b
    hF ε hε hε3 hcone m hm hS
  exact Submission.Obl.SphereFlow__ThreeD__ricci_pinching.final_bounds b hF ε hε hε3 hcone m hm hS
    C₀ hC₀ hpinch
