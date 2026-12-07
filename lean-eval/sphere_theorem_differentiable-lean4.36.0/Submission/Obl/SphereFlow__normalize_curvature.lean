import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.normalize_curvature`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__normalize_curvature`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__normalize_curvature/`
belong to this obligation.
-/

open Bundle Filter
open scoped Manifold ContDiff Topology Bundle

namespace Submission.Obl.SphereFlow__normalize_curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Positive pointwise rescaling of a bundle metric. -/
noncomputable def rescaleMetric
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (κ : M → ℝ) (hκ : ∀ x, 0 < κ x) :
    RiemannianMetric (TangentSpace I : M → Type _) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  refine {
    inner := fun x => κ x • g.inner x
    symm := ?_
    pos := ?_
    continuousAt := ?_
    isVonNBounded := ?_
  }
  · intro x v w
    change κ x * g.inner x v w = κ x * g.inner x w v
    rw [g.symm]
  · intro x v hv
    exact mul_pos (hκ x) (g.pos x v hv)
  · intro x
    exact (g.continuousAt x).const_mul (κ x)
  · intro x
    apply (NormedSpace.isVonNBounded_iff ℝ).mpr
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨(κ x)⁻¹ + 1, ?_⟩
    intro v hv
    change κ x * g.inner x v v < 1 at hv
    have hinner : g.inner x v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    rw [hinner] at hv
    have hsq : ‖v‖ ^ 2 < (κ x)⁻¹ := by
      rw [← one_div]
      apply (lt_div_iff₀ (hκ x)).mpr
      simpa [mul_comm] using hv
    nlinarith [sq_nonneg (‖v‖ - 1 / 2)]

theorem rescaleMetric_inner
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (κ : M → ℝ) (hκ : ∀ x, 0 < κ x) (x : M)
    (v w : TangentSpace I x) :
    (rescaleMetric g κ hκ).inner x v w = κ x * g.inner x v w := rfl

/-- A locally constant real function is smooth on a manifold. -/
theorem contMDiff_of_locallyConstant {κ : M → ℝ} (hκ : IsLocallyConstant κ)
    (n : WithTop ℕ∞) : ContMDiff I 𝓘(ℝ, ℝ) n κ := by
  intro x
  exact contMDiffAt_const.congr_of_eventuallyEq (hκ.eventually_eq x)

/-- A locally constant real function has zero manifold derivative. -/
theorem mvfderiv_of_locallyConstant {κ : M → ℝ} (hκ : IsLocallyConstant κ) (x : M) :
    mvfderiv I κ x = 0 := by
  have heq : κ =ᶠ[𝓝 x] (fun _ => κ x) := hκ.eventually_eq x
  unfold mvfderiv
  rw [heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)), mfderiv_const]
  simp

end Submission.Obl.SphereFlow__normalize_curvature

open Submission.Obl.SphereFlow__normalize_curvature

theorem Submission.SphereFlow.normalize_curvature : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => g.inner x (X x) (Y x))) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (κ : M → ℝ), @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g) cov → IsLocallyConstant κ → (∀ x : M, 0 < κ x) → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) = κ x * (g.inner x (X x) (X x) * g.inner x (Y x) (Y x) - (g.inner x (X x) (Y x)) ^ 2)) → ∃ g' : Bundle.RiemannianMetric (TangentSpace I : M → Type _), (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => g'.inner x (X x) (Y x))) ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g') cov ∧ (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g'.inner x (X x) (X x) = (1 : ℝ) → g'.inner x (Y x) (Y x) = (1 : ℝ) → g'.inner x (X x) (Y x) = (0 : ℝ) → g'.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) = (1 : ℝ)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ g hg cov κ hcov hκ hκpos hcurv
  refine ⟨rescaleMetric g κ hκpos, ?_, ?_, ?_⟩
  · intro X Y hX hY
    change ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (κ * fun x => g.inner x (X x) (Y x))
    exact (contMDiff_of_locallyConstant (I := I) hκ _).mul (hg X Y hX hY)
  · intro Y Z hY hZ x v
    change mvfderiv I (fun y => κ y * g.inner y (Y y) (Z y)) x v =
      κ x * g.inner x (cov Y x v) (Z x) + κ x * g.inner x (Y x) (cov Z x v)
    have hdκ := (contMDiff_of_locallyConstant (I := I) hκ ∞ x).mdifferentiableAt
      (by simp)
    have hdg := (hg Y Z hY hZ x).mdifferentiableAt (by simp)
    rw [mvfderiv_fun_mul hdκ hdg, mvfderiv_of_locallyConstant hκ]
    simp only [smul_zero, add_zero, smul_apply, smul_eq_mul]
    have hcov' : mvfderiv I (fun y => g.inner y (Y y) (Z y)) x v =
        g.inner x (cov Y x v) (Z x) + g.inner x (Y x) (cov Z x v) :=
      hcov Y Z hY hZ x v
    rw [hcov']
    ring
  · intro X Y hX hY x hXX hYY hXY
    simp only [rescaleMetric_inner] at hXX hYY hXY ⊢
    rw [hcurv X Y hX hY x]
    calc
      κ x * (κ x * (g.inner x (X x) (X x) * g.inner x (Y x) (Y x) -
          g.inner x (X x) (Y x) ^ 2)) =
          (κ x * g.inner x (X x) (X x)) * (κ x * g.inner x (Y x) (Y x)) -
          (κ x * g.inner x (X x) (Y x)) ^ 2 := by ring
      _ = 1 := by rw [hXX, hYY, hXY]; norm_num
