import Submission.SphereRegularDerivative
import Submission.SpherePlateau

open scoped Topology unitInterval

noncomputable section

namespace Submission.SphereRegularLocal

open Filter Matrix
open Submission.SphereRegularApprox

variable {m : ℕ}

/-- A smooth Euclidean coordinate model for a sphere loop near one of its
antipode roots, with invertible derivative at that root. -/
structure LocalModel
    (p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (t : Fin (m + 1) → I) where
  coordinate : Domain m → Domain m
  derivative : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  hasFDerivAt :
    HasFDerivAt coordinate
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (n := Fin (m + 1)) derivative) (cubeDomain m t)
  det_ne_zero : derivative.det ≠ 0
  eventually_horizontal :
    (fun u => horizontal m (p u : Target m)) =ᶠ[𝓝 t]
      fun u => coordinate (cubeDomain m u)

/-- Every antipode root of a cubical sphere loop has a transverse smooth
local Euclidean model. -/
def HasRegularAntipode
    (p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)) : Prop :=
  ∀ t, p t = -(SphereGenerator.canonicalBasepoint m) →
    Nonempty (LocalModel p t)

private theorem det_toEuclideanCLM
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (n := Fin (m + 1)) A).det = A.det := by
  change LinearMap.det (Matrix.toEuclideanLin A) = A.det
  exact LinearMap.det_toLpLin 2 A

/-- The regularized representative produced by Sard's theorem is regular at
each of its antipode roots in the local-coordinate sense. -/
theorem regularizedGenLoop_hasRegularAntipode
    {q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (a : SmoothSphereApprox.Approximation q) {y : Domain m}
    (hy : ‖y‖ < 1 / 2)
    (hregular : ∀ v, horizontalMap a v = y →
      (fderiv ℝ (horizontalMap a) v).det ≠ 0) :
    HasRegularAntipode (regularizedGenLoop a y hy) := by
  intro t ht
  let f' :=
    fderiv ℝ (SphereRegularDerivative.normalizedHorizontal a y)
      (cubeDomain m t)
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (n := Fin (m + 1))).symm f'
  have hAmap :
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (n := Fin (m + 1)) A = f' :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (n := Fin (m + 1))).apply_symm_apply f'
  have hf' :
      HasFDerivAt
        (SphereRegularDerivative.normalizedHorizontal a y)
        f' (cubeDomain m t) :=
    (SphereRegularDerivative.contDiff_normalizedHorizontal a y hy)
      |>.differentiable (by simp)
      |>.differentiableAt
      |>.hasFDerivAt
  have hdetf : f'.det ≠ 0 :=
    SphereRegularDerivative.det_fderiv_normalizedHorizontal_ne_zero
      a hy hregular t ht
  have hdetA : A.det ≠ 0 := by
    rw [← det_toEuclideanCLM A, hAmap]
    exact hdetf
  refine ⟨{
    coordinate :=
      SphereRegularDerivative.normalizedHorizontal a y
    derivative := A
    hasFDerivAt := ?_
    det_ne_zero := hdetA
    eventually_horizontal := ?_
  }⟩
  · rw [hAmap]
    exact hf'
  · exact Filter.Eventually.of_forall fun u =>
      (SphereRegularDerivative.normalizedHorizontal_cubeDomain
        a y hy u).symm

/-- A plateau postcomposition is literally the identity near every antipode
root, so it preserves transverse local models. -/
theorem plateau_hasRegularAntipode
    (d : SpherePlateau.Datum)
    (p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (hp : HasRegularAntipode p) :
    HasRegularAntipode (SpherePlateau.genLoop d p) := by
  intro t ht
  have hpt :
      p t = -(SphereGenerator.canonicalBasepoint m) :=
    (SpherePlateau.map_eq_antipode_iff d (p t)).mp ht
  obtain ⟨model⟩ := hp t hpt
  refine ⟨{
    coordinate := model.coordinate
    derivative := model.derivative
    hasFDerivAt := model.hasFDerivAt
    det_ne_zero := model.det_ne_zero
    eventually_horizontal := ?_
  }⟩
  have hvertical :
      vertical m (p t) = 1 := by
    rw [hpt]
    simp [vertical, coe_canonicalBasepoint]
  have hcontinuous :
      Continuous
        (fun u : Fin (m + 1) → I =>
          vertical m (p u)) := by
    fun_prop
  have hupper :
      ∀ᶠ u in 𝓝 t, d.upper ≤ vertical m (p u) := by
    have hnhds :
        ∀ᶠ z in 𝓝 (vertical m (p t)), d.upper < z := by
      rw [hvertical]
      exact eventually_gt_nhds d.upper_lt_one
    apply
      (hcontinuous.continuousAt.eventually
        hnhds).mono
    intro u hu
    exact hu.le
  filter_upwards [model.eventually_horizontal, hupper] with u hu hcap
  change
    horizontal m
        (SpherePlateau.map d (p u) : Target m) =
      model.coordinate (cubeDomain m u)
  rw [SpherePlateau.map_eq_self_of_upper_le_vertical d hcap]
  exact hu

/-- Pull a regular local model back through a smooth cubical
reparametrization whose ambient derivative is invertible. -/
theorem precomp_hasRegularAntipode
    (p r : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (ψ : (Fin (m + 1) → I) → (Fin (m + 1) → I))
    (φ : Domain m → Domain m)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hr : ∀ t, r t = p (ψ t))
    (hψ : Continuous ψ)
    (hφ : ∀ t, cubeDomain m (ψ t) = φ (cubeDomain m t))
    (hφderiv : ∀ t,
      HasFDerivAt φ
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (n := Fin (m + 1)) B) (cubeDomain m t))
    (hB : B.det ≠ 0)
    (hp : HasRegularAntipode p) :
    HasRegularAntipode r := by
  intro t ht
  have hroot :
      p (ψ t) = -(SphereGenerator.canonicalBasepoint m) := by
    rw [← hr t]
    exact ht
  obtain ⟨model⟩ := hp (ψ t) hroot
  refine ⟨{
    coordinate := model.coordinate ∘ φ
    derivative := model.derivative * B
    hasFDerivAt := ?_
    det_ne_zero := ?_
    eventually_horizontal := ?_
  }⟩
  · have hmodel := model.hasFDerivAt
    rw [hφ t] at hmodel
    have hcomp :=
      hmodel.comp (cubeDomain m t) (hφderiv t)
    exact hcomp.congr_fderiv <|
      ((Matrix.toEuclideanCLM (𝕜 := ℝ)
        (n := Fin (m + 1))).map_mul model.derivative B).symm
  · rw [Matrix.det_mul]
    exact mul_ne_zero model.det_ne_zero hB
  · have heventually :
        (fun u => horizontal m (p (ψ u) : Target m)) =ᶠ[𝓝 t]
          fun u => model.coordinate (cubeDomain m (ψ u)) :=
      model.eventually_horizontal.comp_tendsto hψ.continuousAt
    filter_upwards [heventually] with u hu
    rw [hr u]
    change
      horizontal m (p (ψ u) : Target m) =
        model.coordinate (φ (cubeDomain m u))
    rw [← hφ u]
    exact hu

end Submission.SphereRegularLocal
