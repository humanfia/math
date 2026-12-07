import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Convert
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.Ricci.bounded_curvature_coordinate_jets`

Shi's derivative estimates in coordinates. The tensor calculus is done in a differential ring
(`Ring`, `CovBasic`, `Inner`, `Parallel`, `Base`, `Commutator`, `Structure`): under Ricci flow,
`(∂ₜ - Δ) ∇ᵐ Rm` is a sum of parallel bilinear expressions in `∇ⁱ Rm`, `∇ʲ Rm` with `i + j = m`.
In charts (`ChartRing`) these identities hold for the coordinate metric; `|∇ᵐ Rm|²` is
chart-independent (`Intrinsic`, `LinAlgT`), so the maximum principle on the compact manifold
bounds it on `[T/4, T)` (`ShiBound`). Integrating `∂ₜ Γ = P ⋆ ∇Ric` bounds every spatial
derivative of the metric, and the flow equation bounds all mixed derivatives (`Convert`).
-/

open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets in
theorem Submission.SphereFlow.Ricci.bounded_curvature_coordinate_jets : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M], (fun (flow : WithTop ℝ → (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) → (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) → Prop) => ∀ T : ℝ, 0 < T → ∀ (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), flow (T : WithTop ℝ) g c R → ∀ C : ℝ, 0 ≤ C → (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ a b d e : TangentSpace I x, |(g t).inner x (R t x a b d) e| ≤ C * Real.sqrt ((g t).inner x a a) * Real.sqrt ((g t).inner x b b) * Real.sqrt ((g t).inner x d d) * Real.sqrt ((g t).inner x e e)) → ∀ A : ℝ, 1 ≤ A → (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x, A⁻¹ * (g 0).inner x v v ≤ (g t).inner x v v ∧ (g t).inner x v v ≤ A * (g 0).inner x v v) → (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x : M, ∀ s : Set E, IsCompact s → s ⊆ (extChartAt I x).target → ∀ k : ℕ, ∃ B : ℝ, ∀ t ∈ Set.Ico (T / 2) T, ∀ y ∈ s, ‖iteratedFDeriv ℝ k (fun p : ℝ × E => (g p.1).inner ((extChartAt I x).symm p.2) (X ((extChartAt I x).symm p.2)) (Y ((extChartAt I x).symm p.2))) (t, y)‖ ≤ B)) (fun L g c R => ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧ (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) t))) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ T hT g c R hflow C hC hR A hA hcomp
    X Y hX hY x s hs hsub k
  have hdom : {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < (T : WithTop ℝ)} = Set.Ico 0 T := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_Ico, WithTop.coe_lt_coe]
  obtain ⟨hsm, hper⟩ := hflow
  have hmem : ∀ t ∈ Set.Ico (0 : ℝ) T,
      t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < (T : WithTop ℝ)} := fun t ht => by
    rw [hdom]; exact ht
  have hF : Shi.Flow T g c R :=
    { sm := by rw [hdom] at hsm; exact hsm
      cs := fun t ht => (hper t (hmem t ht)).1
      tor := fun t ht => (hper t (hmem t ht)).2.1
      met := fun t ht => (hper t (hmem t ht)).2.2.1
      curv := fun t ht => (hper t (hmem t ht)).2.2.2.1
      ev := fun t ht x v => by
        have h := (hper t (hmem t ht)).2.2.2.2 x v
        rwa [hdom] at h }
  exact Shi.coordinate_jets T hT g c R hF C hC hR A hA hcomp X Y hX hY x s hs hsub k
