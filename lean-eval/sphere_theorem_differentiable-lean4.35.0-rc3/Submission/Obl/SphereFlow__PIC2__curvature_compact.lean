import Submission.Obl.SphereFlow__PIC2__curvature_compact.LocalCompact
import Submission.Obl.SphereFlow__PIC2__curvature_compact.PIC2

/-!
The curvature tensors in orthonormal frames form a compact subset of the strict PIC2 cone.
The proof uses the curvature symmetries to establish pointwise dependence, then covers the
compact base by finitely many compact neighborhoods with bounded frame coefficients.
-/

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__PIC2__curvature_compact

open Submission.Obl.SphereFlow__quarter_pinched_pic2

set_option maxHeartbeats 1000000

theorem finish : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), 4 ≤ Module.finrank ℝ E → ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ cov : CovariantDerivative I E (TangentSpace I : M → Type _), cov.ContMDiffCovariantDerivative (⊤ : ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → (∀ X : Fin 4 → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) → ∀ x : M, (∀ i j, g₀.inner x (X i x) (X j x) = if i = j then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 2) (X 2) x) (X 0 x) + a ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 3) (X 3) x) (X 0 x) + b ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 1) (X 2) (X 2) x) (X 1 x) + a ^ 2 * b ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 1) (X 3) (X 3) x) (X 1 x) - 2 * a * b * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 1) (X 3) x) (X 2 x)) → ∃ K : Set (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ), IsCompact K ∧ (∀ R ∈ K, ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) ∧ ∀ e : Fin 4 → Fin (Module.finrank ℝ E) → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 < (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l)) ∧ (∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) → ∀ x : M, (∀ i j, g₀.inner x (X i x) (X j x) = if i = j then 1 else 0) → (fun i j k l => g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X i) (X j) (X l) x) (X k x)) ∈ K) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ g₀ hn hg cov hc htor hmet hpic
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, hg, fun _ _ _ ↦ rfl⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := hc
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hinner (x : M) (v w : TangentSpace I x) : inner ℝ v w = g₀.inner x v w := rfl
  have hp : FieldPIC2 cov := by
    intro X x hx a b ha hb
    have hx' : ∀ i j, g₀.inner x (X i x) (X j x) = if i = j then 1 else 0 := by
      intro i j
      by_cases hij : i = j <;> simpa only [metricForm_apply, hinner, hij, ite_eq_left, ite_eq_right] using hx i j
    have h := hpic (fun i ↦ X i) (fun i ↦ (X i).contMDiff) x hx' a b ha hb
    simpa only [frameTensor, curvatureForm_apply, curvature_eq cov htor, hinner] using h
  obtain ⟨K, hK, hframes, hcover⟩ := compact_frames cov htor hmet
  refine ⟨K, hK, ?_, ?_⟩
  · intro R hR
    obtain ⟨X, x, hX, rfl⟩ := hframes R hR
    exact ⟨frameTensor_algebraic cov htor hmet X x, frameTensor_strict cov hp X x hX⟩
  · intro X hX x hx
    let Y : Fin (Module.finrank ℝ E) → Fields I M := fun i ↦ ⟨X i, hX i⟩
    have hY : IsFrame Y x := by
      intro i j
      change inner ℝ (X i x) (X j x) = _
      rw [hinner]
      by_cases hij : i = j <;> simpa only [hij, ite_eq_left, ite_eq_right] using hx i j
    have heq : frameTensor cov Y x =
        (fun i j k l ↦ g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X i) (X j) (X l) x) (X k x)) := by
      funext i j k l
      rw [frameTensor, curvatureForm_apply, curvature_eq cov htor, hinner]
      rfl
    exact heq ▸ hcover Y x hY

end Submission.Obl.SphereFlow__PIC2__curvature_compact

theorem Submission.SphereFlow.PIC2.curvature_compact : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), 4 ≤ Module.finrank ℝ E → ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ cov : CovariantDerivative I E (TangentSpace I : M → Type _), cov.ContMDiffCovariantDerivative (⊤ : ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → (∀ X : Fin 4 → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) → ∀ x : M, (∀ i j, g₀.inner x (X i x) (X j x) = if i = j then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 2) (X 2) x) (X 0 x) + a ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 3) (X 3) x) (X 0 x) + b ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 1) (X 2) (X 2) x) (X 1 x) + a ^ 2 * b ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 1) (X 3) (X 3) x) (X 1 x) - 2 * a * b * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 1) (X 3) x) (X 2 x)) → ∃ K : Set (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ), IsCompact K ∧ (∀ R ∈ K, ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) ∧ ∀ e : Fin 4 → Fin (Module.finrank ℝ E) → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 < (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l)) ∧ (∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) → ∀ x : M, (∀ i j, g₀.inner x (X i x) (X j x) = if i = j then 1 else 0) → (fun i j k l => g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X i) (X j) (X l) x) (X k x)) ∈ K) := by
  exact Submission.Obl.SphereFlow__PIC2__curvature_compact.finish
