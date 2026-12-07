import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__conformal_surface_rounding.Curvature
import Submission.Obl.SphereFlow__metric_regularity
import Submission.Obl.SphereFlow__connection_regularity
import Submission.Obl.SphereFlow__quarter_pinched_pic2
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.conformal_surface_rounding`

The conformal change formula on a surface. With `g = e^{2u} g₀` (`confMetric`) and its
Levi-Civita connection `cov' = cov + confForm u` (`confCov`, built in `Conformal.lean`):

* `g` is smooth (o003), `cov'` is torsion-free and `g`-compatible (`Conformal.lean`), hence smooth
  (o004);
* at a `g₀`-orthonormal pair, `g₀(R'(X,Y)Y,X) = K₀ - Δu + (Xu)² + (Yu)² - |du|²`
  (`Curvature.lean`), and in dimension 2 the last three terms cancel (Parseval);
* a `g`-orthonormal pair becomes `g₀`-orthonormal after multiplication by the constant `e^{u(x)}`;
  curvature is homogeneous in constant factors (o006), and the Liouville equation
  `Δu = K₀ - k e^{2u}` gives `g(R'(X,Y)Y,X) = k`.
-/

open Bundle VectorField
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false
namespace Submission.Obl.SphereFlow__conformal_surface_rounding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open Submission.Obl.SphereFlow__quarter_pinched_pic2 in
/-- Curvature is homogeneous of degree three under constant rescaling of the fields. -/
lemma curv_const_smul (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (htor : cov.torsion = 0)
    {X Y : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y)) (c : ℝ) (x : M) :
    LeanEval.Geometry.SphereTheorem.curv cov (fun y => c • X y) (fun y => c • Y y)
      (fun y => c • Y y) x = (c * c * c) • LeanEval.Geometry.SphereTheorem.curv cov X Y Y x := by
  let X' : Fields I M := ⟨X, hX⟩
  let Y' : Fields I M := ⟨Y, hY⟩
  have h1 := curvature_eq cov htor (c • X') (c • Y') (c • Y') x
  have h2 := curvature_eq cov htor X' Y' Y' x
  rw [curvature_smul_left, curvature_smul_middle, curvature_smul_right] at h1
  simp only [ContMDiffSection.coe_smul, Pi.smul_apply] at h1
  have h1' : c • c • c • (curvature cov X' Y' Y') x = LeanEval.Geometry.SphereTheorem.curv cov
      (fun y => c • X y) (fun y => c • Y y) (fun y => c • Y y) x := h1
  have h2' : (curvature cov X' Y' Y') x = LeanEval.Geometry.SphereTheorem.curv cov X Y Y x := h2
  rw [← h1', h2', mul_smul, mul_smul]

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

lemma confMetric_contMDiff [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M]
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((confMetric I u).inner x)) := by
  apply Submission.SphereFlow.metric_regularity
  intro X Y hX hY
  have h1 : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => Real.exp (2 * u x)) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hu)
  exact h1.mul (contMDiff_inner hX hY)

theorem conformal_sectional (hdim : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {u : M → ℝ} (k : ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    [hc' : CovariantDerivative.ContMDiffCovariantDerivative (confCov I cov u) ∞]
    (hL : ∀ (X Y : Π x : M, TangentSpace I x), ContMDiff I I.tangent ∞ (T% X) →
      ContMDiff I I.tangent ∞ (T% Y) → ∀ x : M,
      inner ℝ (X x) (X x) = (1 : ℝ) → inner ℝ (Y x) (Y x) = (1 : ℝ) →
      inner ℝ (X x) (Y x) = (0 : ℝ) →
      (mvfderiv I (fun y => mvfderiv I u y (X y)) x (X x) - mvfderiv I u x (cov X x (X x)))
        + (mvfderiv I (fun y => mvfderiv I u y (Y y)) x (Y x) - mvfderiv I u x (cov Y x (Y x)))
        = inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)
          - k * Real.exp (2 * u x))
    {X Y : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y)) (x : M)
    (hXX : (confMetric I u).inner x (X x) (X x) = 1)
    (hYY : (confMetric I u).inner x (Y x) (Y x) = 1)
    (hXY : (confMetric I u).inner x (X x) (Y x) = 0) :
    (confMetric I u).inner x (LeanEval.Geometry.SphereTheorem.curv (confCov I cov u) X Y Y x)
      (X x) = k := by
  rw [confMetric_inner] at hXX hYY hXY ⊢
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = Real.exp (u x) := ⟨_, rfl⟩
  have hc0 : 0 < c := hcdef ▸ Real.exp_pos _
  have hc2 : Real.exp (2 * u x) = c * c := by
    rw [hcdef, ← Real.exp_add]
    ring_nf
  rw [hc2] at hXX hYY hXY ⊢
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : Π y : M, TangentSpace I y, X₀ = fun y => c • X y := ⟨_, rfl⟩
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀ : Π y : M, TangentSpace I y, Y₀ = fun y => c • Y y := ⟨_, rfl⟩
  have hX₀s : ContMDiff I I.tangent ∞ (T% X₀) := by
    rw [hX₀]
    exact hX.const_smul_section
  have hY₀s : ContMDiff I I.tangent ∞ (T% Y₀) := by
    rw [hY₀]
    exact hY.const_smul_section
  have hX₀x : X₀ x = c • X x := by rw [hX₀]
  have hY₀x : Y₀ x = c • Y x := by rw [hY₀]
  have h11 : inner ℝ (X₀ x) (X₀ x) = (1 : ℝ) := by
    rw [hX₀x, real_inner_smul_left, real_inner_smul_right, ← hXX]
    ring
  have h22 : inner ℝ (Y₀ x) (Y₀ x) = (1 : ℝ) := by
    rw [hY₀x, real_inner_smul_left, real_inner_smul_right, ← hYY]
    ring
  have h12 : inner ℝ (X₀ x) (Y₀ x) = (0 : ℝ) := by
    rw [hX₀x, hY₀x, real_inner_smul_left, real_inner_smul_right, ← hXY]
    ring
  have hcore := inner_curv_confCov cov htor hmet hu hX₀s hY₀s x h11 h22 h12
  have hpar := parseval_two hdim (X₀ x) (Y₀ x) (grad I u x) h11 h22 h12
  rw [inner_grad, inner_grad, inner_grad] at hpar
  have hliou := hL X₀ Y₀ hX₀s hY₀s x h11 h22 h12
  rw [hc2] at hliou
  have hscale : LeanEval.Geometry.SphereTheorem.curv (confCov I cov u) X₀ Y₀ Y₀ x =
      (c * c * c) • LeanEval.Geometry.SphereTheorem.curv (confCov I cov u) X Y Y x := by
    rw [hX₀, hY₀]
    exact curv_const_smul (confCov I cov u) (confCov_torsion cov u htor) hX hY c x
  have hL' : inner ℝ (LeanEval.Geometry.SphereTheorem.curv (confCov I cov u) X₀ Y₀ Y₀ x) (X₀ x) =
      c * c * c * (c * inner ℝ (LeanEval.Geometry.SphereTheorem.curv (confCov I cov u)
        X Y Y x) (X x)) := by
    rw [hscale, hX₀x, real_inner_smul_left, real_inner_smul_right]
  have h4 : c * c * (c * c * inner ℝ (LeanEval.Geometry.SphereTheorem.curv (confCov I cov u)
      X Y Y x) (X x) - k) = 0 := by
    linear_combination hcore - hL' - hliou - hpar
  have hcc : c * c ≠ 0 := by positivity
  have h5 := (mul_eq_zero.mp h4).resolve_left hcc
  linarith

theorem _root_.Submission.SphereFlow.conformal_surface_rounding : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 2 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → ∀ (u : M → ℝ) (k : ℝ), ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) u → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → (mvfderiv I (fun y : M => mvfderiv I u y (X y)) x (X x) - mvfderiv I u x (cov X x (X x))) + (mvfderiv I (fun y : M => mvfderiv I u y (Y y)) x (Y x) - mvfderiv I u x (cov Y x (Y x))) = g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) - k * Real.exp (2 * u x)) → ∃ (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (cov' : CovariantDerivative I E (TangentSpace I : M → Type _)), ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)) ∧ CovariantDerivative.ContMDiffCovariantDerivative cov' ((⊤ : ℕ∞) : WithTop ℕ∞) ∧ cov'.torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g) cov' ∧ (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g.inner x (X x) (X x) = (1 : ℝ) → g.inner x (Y x) (Y x) = (1 : ℝ) → g.inner x (X x) (Y x) = (0 : ℝ) → g.inner x (LeanEval.Geometry.SphereTheorem.curv cov' X Y Y x) (X x) = k) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ g₀ hdim hg₀ cov hcov htor hmet u k hu hL
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, hg₀, fun _ _ _ ↦ rfl⟩
  have := hcov
  have hg := confMetric_contMDiff (I := I) hu
  have htor' := confCov_torsion cov u htor
  have hmet' := confCov_compat cov hu hmet
  have hcov' := Submission.SphereFlow.connection_regularity (confMetric I u) hg (confCov I cov u)
    htor' hmet'
  have := hcov'
  refine ⟨confMetric I u, confCov I cov u, hg, hcov', htor', hmet', ?_⟩
  intro X Y hX hY x hXX hYY hXY
  exact conformal_sectional hdim cov htor hmet k hu hL hX hY x hXX hYY hXY

end Submission.Obl.SphereFlow__conformal_surface_rounding
