import Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.Geometry
import Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.Smooth

/-!
A sectional bound on global smooth test fields controls the full tensor, uniformly in time.
Smooth fields realize every tangent vector. Curvature symmetries and Berger polarization
then give the explicit constant `8 * |K|`, including in dimensions zero and one.
-/

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound

theorem finish : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M], (fun (flow : WithTop ℝ → (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) → (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) → Prop) => ∀ T : ℝ, 0 < T → ∀ (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), flow (T : WithTop ℝ) g c R → ∀ K : ℝ, (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → (g t).inner x (X x) (X x) = 1 → (g t).inner x (Y x) (Y x) = 1 → (g t).inner x (X x) (Y x) = 0 → |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (c t) X Y Y x) (X x)| ≤ K) → ∃ C : ℝ, 0 ≤ C ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ a b d e : TangentSpace I x, |(g t).inner x (R t x a b d) e| ≤ C * Real.sqrt ((g t).inner x a a) * Real.sqrt ((g t).inner x b b) * Real.sqrt ((g t).inner x d d) * Real.sqrt ((g t).inner x e e))) (fun L g c R => ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧ (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) t))) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ T hT g c R hflow K hsec
  have hJ : {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < (T : WithTop ℝ)} = Set.Ico 0 T := by
    ext t
    simp
  rw [hJ] at hflow
  refine ⟨8 * |K|, by positivity, ?_⟩
  intro t ht x a b d e
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨(g t).inner,
      Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.metric_slice_smooth
        g (Set.Ico 0 T) hflow.1 ht,
      fun _ _ _ => rfl⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative (c t) ∞ := (hflow.2 t ht).1
  exact tensor_curvature_bound (c t) (hflow.2 t ht).2.1 (hflow.2 t ht).2.2.1
    (R t) (hflow.2 t ht).2.2.2.1 K
    (fun X Y hX hY y hXX hYY hXY => hsec t ht y X Y hX hY hXX hYY hXY)
    x a b d e

end Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound

theorem Submission.SphereFlow.Ricci.sectional_full_tensor_bound : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M], (fun (flow : WithTop ℝ → (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) → (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) → Prop) => ∀ T : ℝ, 0 < T → ∀ (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), flow (T : WithTop ℝ) g c R → ∀ K : ℝ, (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → (g t).inner x (X x) (X x) = 1 → (g t).inner x (Y x) (Y x) = 1 → (g t).inner x (X x) (Y x) = 0 → |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (c t) X Y Y x) (X x)| ≤ K) → ∃ C : ℝ, 0 ≤ C ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ a b d e : TangentSpace I x, |(g t).inner x (R t x a b d) e| ≤ C * Real.sqrt ((g t).inner x a a) * Real.sqrt ((g t).inner x b b) * Real.sqrt ((g t).inner x d d) * Real.sqrt ((g t).inner x e e))) (fun L g c R => ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧ (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) t))) :=
  Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.finish
