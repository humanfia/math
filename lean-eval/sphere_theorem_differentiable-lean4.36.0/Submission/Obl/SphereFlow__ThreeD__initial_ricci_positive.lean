import Submission.Obl.SphereFlow__ThreeD__initial_ricci_positive.Algebra
import Submission.Obl.SphereFlow__ThreeD__initial_ricci_positive.Geometry

set_option linter.unusedVariables false

/-!
Positive sectional curvature implies positive Ricci trace. Smooth Levi-Civita
uniqueness identifies the supplied connection with the connection representing
the tensor. Smooth extension then gives the pointwise sectional inequality,
and an orthonormal-basis trace computation proves the result.
-/

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__ThreeD__initial_ricci_positive

theorem initial_ricci_positive_aux : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 3 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov (⊤ : ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 → g₀.inner x (X x) (Y x) = 0 → 0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)) → ∀ (c₀ : CovariantDerivative I E (TangentSpace I : M → Type _)) (R₀ : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), CovariantDerivative.ContMDiffCovariantDerivative c₀ (⊤ : ℕ∞) → c₀.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) c₀ → (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R₀ x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv c₀ X Y Z x) → (∀ x (v : TangentSpace I x), v ≠ 0 → 0 < LinearMap.trace ℝ E (((R₀ x).flip v).flip v)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hdim hg cov hc htor hmet hsec
    c₀ R₀ hc₀ htor₀ hmet₀ hR x v hv
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, hg, fun _ _ _ ↦ rfl⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := hc
  let : CovariantDerivative.ContMDiffCovariantDerivative c₀ ∞ := hc₀
  have hcov := Submission.Seed.SphereBridge.isLeviCivitaConnection cov htor hmet
  have hc₀' := Submission.Seed.SphereBridge.isLeviCivitaConnection c₀ htor₀ hmet₀
  have hdiag (w : TangentSpace I x) : R₀ x w w w = 0 := by
    obtain ⟨W, hW, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq w
    rw [hR W W W hW hW hW x]
    simp only [LeanEval.Geometry.SphereTheorem.curv, VectorField.mlieBracket_self,
      Pi.zero_apply, map_zero, sub_self]
    rfl
  have hsec' (u w : TangentSpace I x)
      (hu : g₀.inner x u u = 1) (hw : g₀.inner x w w = 1) (huw : g₀.inner x u w = 0) :
      0 < g₀.inner x (R₀ x u w w) u := by
    obtain ⟨U, hU, hUx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq u
    obtain ⟨W, hW, hWx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq w
    have h := hsec U W hU hW x
      (by rw [hUx]; exact hu) (by rw [hWx]; exact hw)
      (by rw [hUx, hWx]; exact huw)
    have heq := curv_eq_of_leviCivita cov c₀ hcov hc₀' ⟨U, hU⟩ ⟨W, hW⟩ ⟨W, hW⟩ x
    change LeanEval.Geometry.SphereTheorem.curv cov U W W x =
      LeanEval.Geometry.SphereTheorem.curv c₀ U W W x at heq
    rw [heq, ← hR U W W hU hW hW x, hUx, hWx] at h
    exact h
  exact trace_pos (V := TangentSpace I x) (R₀ x) hdim hdiag hsec' v hv

end Submission.Obl.SphereFlow__ThreeD__initial_ricci_positive

theorem Submission.SphereFlow.ThreeD.initial_ricci_positive : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 3 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov (⊤ : ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 → g₀.inner x (X x) (Y x) = 0 → 0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)) → ∀ (c₀ : CovariantDerivative I E (TangentSpace I : M → Type _)) (R₀ : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), CovariantDerivative.ContMDiffCovariantDerivative c₀ (⊤ : ℕ∞) → c₀.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) c₀ → (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R₀ x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv c₀ X Y Z x) → (∀ x (v : TangentSpace I x), v ≠ 0 → 0 < LinearMap.trace ℝ E (((R₀ x).flip v).flip v)) :=
  Submission.Obl.SphereFlow__ThreeD__initial_ricci_positive.initial_ricci_positive_aux
