-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/PullbackHom.lean, DifferentialGeometry/Geometry/Connection/Laplacian/PullbackHom.lean, DifferentialGeometry/Geometry/Connection/TensorNabla/AlternatingEndomorphismPullback.lean, DifferentialGeometry/Geometry/Connection/SubbundlePullback.lean, DifferentialGeometry/Geometry/Connection/MetricCompatibility/ExteriorSubmodule.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Bundle.Hom
import Submission.DG.Bundle.Equiv
import Submission.DG.Geometry.Connection.Pullback
import Submission.DG.Geometry.Connection.HomBundle.Basic
import Submission.DG.Geometry.Connection.Laplacian.VectorBundle
import Submission.DG.Tensor.Alternating.BundleCompSmooth
import Submission.DG.Geometry.Connection.TensorNabla.Alternating
import Submission.DG.Geometry.Connection.Subbundle
import Submission.DG.Geometry.Connection.MetricCompatibility.ExteriorPower

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/PullbackHom.lean ======
section


noncomputable section

open Bundle CovariantDerivative
open scoped Manifold ContDiff

namespace DifferentialGeometry.HomConnectionGen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F₁ F₂ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ I]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]

variable [∀ x, T2Space (V₂ x)]

theorem homBundleCovariantDerivativeGen_pullbackFiberwiseLinearEquiv
    (φ : ∀ x, V₁ x ≃L[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) 1
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (F₁ →L[ℝ] F₂)
        (fun x => V₁ x →L[ℝ] V₂ x))))
    (cov : CovariantDerivative I F₂ V₂) :
    homBundleCovariantDerivativeGen I M F₁ V₁ F₂ V₂
      (pullbackFiberwiseLinearEquiv (fun x => (φ x).toLinearEquiv) hφ.clm_bundle_map cov)
      cov (fun x => (φ x).toContinuousLinearMap) = 0 := by
  funext x
  ext v w
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (F := F₁)
    (V := V₁) (n := (⊤ : ℕ∞)) x w
  rw [← hX, ← hY]
  rw [homBundleCovariantDerivativeGen_apply_of_mdifferentiableAt I M F₁ V₁ F₂ V₂
    _ cov _ ((hφ x).mdifferentiableAt (by simp)) X.mdifferentiableAt Y.mdifferentiableAt]
  have hp := CovariantDerivative.map_pullbackFiberwiseLinearEquiv_apply
    (fun x => (φ x).toLinearEquiv) hφ.clm_bundle_map cov (fun y => Y y) x (X x)
  change cov (fun y => φ y (Y y)) x (X x) -
    φ x (pullbackFiberwiseLinearEquiv (fun x => (φ x).toLinearEquiv)
      hφ.clm_bundle_map cov (fun y => Y y) x (X x)) = 0
  exact sub_eq_zero.mpr hp.symm

variable [ContMDiffVectorBundle ∞ F₂ V₂ I]

theorem map_homBundleCovariantDerivativeGen_conjugate
    (φ : ∀ x, V₁ x ≃L[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) 1
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (F₁ →L[ℝ] F₂)
        (fun x => V₁ x →L[ℝ] V₂ x))))
    (cov : CovariantDerivative I F₂ V₂)
    {A : ∀ x, V₂ x →L[ℝ] V₂ x} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(ℝ, F₂ →L[ℝ] F₂))
      (fun y => (⟨y, A y⟩ : TotalSpace (F₂ →L[ℝ] F₂)
        (fun y => V₂ y →L[ℝ] V₂ y))) x)
    (v : TangentSpace I x) :
    (φ x).toContinuousLinearMap.comp
      (homBundleCovariantDerivativeGen I M F₁ V₁ F₁ V₁
        (pullbackFiberwiseLinearEquiv (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map cov)
        (pullbackFiberwiseLinearEquiv (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map cov)
        (fun y => (φ y).symm.toContinuousLinearMap.comp
          ((A y).comp (φ y).toContinuousLinearMap)) x v) =
      (homBundleCovariantDerivativeGen I M F₂ V₂ F₂ V₂ cov cov A x v).comp
        (φ x).toContinuousLinearMap := by
  let _ : CompleteSpace F₁ := FiniteDimensional.complete ℝ F₁
  let D := pullbackFiberwiseLinearEquiv (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map cov
  let B := fun y => (φ y).symm.toContinuousLinearMap.comp
    ((A y).comp (φ y).toContinuousLinearMap)
  have hφinv : ContMDiff I (I.prod 𝓘(ℝ, F₂ →L[ℝ] F₁)) 1
      (fun y => (⟨y, (φ y).symm.toContinuousLinearMap⟩ : TotalSpace (F₂ →L[ℝ] F₁)
        (fun y => V₂ y →L[ℝ] V₁ y))) := by
    simpa only [ContinuousLinearMap.inverse_equiv] using
      hφ.clm_bundle_inverse (fun _ => ContinuousLinearMap.isInvertible_equiv)
  have hφx := (hφ x).mdifferentiableAt (by simp)
  have hBx := ((hφinv x).mdifferentiableAt (by simp)).clm_bundle_comp
    (hA.clm_bundle_comp hφx)
  have hp : homBundleCovariantDerivativeGen I M F₁ V₁ F₂ V₂
      D cov (fun y => (φ y).toContinuousLinearMap) = 0 :=
    homBundleCovariantDerivativeGen_pullbackFiberwiseLinearEquiv φ hφ cov
  have hl := homBundleCovariantDerivativeGen_comp D D cov hBx hφx v
  have hr := homBundleCovariantDerivativeGen_comp D cov cov hφx hA v
  have heq : (fun y => (φ y).toContinuousLinearMap.comp (B y)) =
      (fun y => (A y).comp (φ y).toContinuousLinearMap) := by
    funext y
    ext w
    simp [B]
  change (φ x).toContinuousLinearMap.comp
      (homBundleCovariantDerivativeGen I M F₁ V₁ F₁ V₁ D D B x v) = _
  change homBundleCovariantDerivativeGen I M F₁ V₁ F₂ V₂ D cov
    (fun y => (φ y).toContinuousLinearMap.comp (B y)) x v = _ at hl
  rw [hp] at hl hr
  simp only [Pi.zero_apply, zero_apply, ContinuousLinearMap.zero_comp, zero_add,
    ContinuousLinearMap.comp_zero, add_zero] at hl hr
  rw [← hl, heq, hr]

end DifferentialGeometry.HomConnectionGen
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/PullbackHom.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/Laplacian/PullbackHom.lean ======
section


noncomputable section

open Bundle CovariantDerivative
open DifferentialGeometry.HomConnectionGen
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F₁ F₂ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, NormedAddCommGroup (V₁ x)] [∀ x, NormedSpace ℝ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ I]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, NormedAddCommGroup (V₂ x)] [∀ x, NormedSpace ℝ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ I]

theorem map_secondCovDeriv_hom_conjugate
    (φ : ∀ x, V₁ x ≃L[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) 1
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (F₁ →L[ℝ] F₂)
        (fun x => V₁ x →L[ℝ] V₂ x))))
    (cov : CovariantDerivative I F₂ V₂) [ContMDiffCovariantDerivative cov ∞]
    (base : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Cₛ^∞⟮I; F₂ →L[ℝ] F₂, (fun x => V₂ x →L[ℝ] V₂ x)⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (X : TangentSpace I x) :
    let D := pullbackFiberwiseLinearEquiv (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map cov
    let DE := homBundleCovariantDerivativeGen I M F₁ V₁ F₁ V₁ D D
    let CE := homBundleCovariantDerivativeGen I M F₂ V₂ F₂ V₂ cov cov
    let B := fun y => (φ y).symm.toContinuousLinearMap.comp
      ((A y).comp (φ y).toContinuousLinearMap)
    (φ x).toContinuousLinearMap.comp
      (DE (covApply DE (fun y => Y y) B) x X - DE B x (base (fun y => Y y) x X)) =
      (CE (covApply CE (fun y => Y y) (fun y => A y)) x X -
        CE (fun y => A y) x (base (fun y => Y y) x X)).comp (φ x).toContinuousLinearMap := by
  dsimp only
  let D := pullbackFiberwiseLinearEquiv (fun y => (φ y).toLinearEquiv)
    hφ.clm_bundle_map cov
  let DE := homBundleCovariantDerivativeGen I M F₁ V₁ F₁ V₁ D D
  let CE := homBundleCovariantDerivativeGen I M F₂ V₂ F₂ V₂ cov cov
  let B := fun y => (φ y).symm.toContinuousLinearMap.comp
    ((A y).comp (φ y).toContinuousLinearMap)
  have hfirst (T : Cₛ^∞⟮I; F₂ →L[ℝ] F₂, (fun y => V₂ y →L[ℝ] V₂ y)⟯)
      (y : M) (v : TangentSpace I y) :
      (φ y).toContinuousLinearMap.comp
        (DE (fun z => (φ z).symm.toContinuousLinearMap.comp
          ((T z).comp (φ z).toContinuousLinearMap)) y v) =
        (CE (fun z => T z) y v).comp (φ y).toContinuousLinearMap :=
    map_homBundleCovariantDerivativeGen_conjugate φ hφ cov
      T.mdifferentiableAt v
  let C : Cₛ^∞⟮I; F₂ →L[ℝ] F₂, (fun y => V₂ y →L[ℝ] V₂ y)⟯ :=
    ⟨covApply CE Y (fun y => A y), contMDiffOn_univ.mp
      (covApply_contMDiffOn (cov := CE) Y.contMDiff
        (by simpa using A.contMDiff))⟩
  have hDB : covApply DE Y B = fun y => (φ y).symm.toContinuousLinearMap.comp
      ((C y).comp (φ y).toContinuousLinearMap) := by
    funext y
    ext z
    apply (φ y).injective
    have h := congrArg (fun L => L z) (hfirst A y (Y y))
    simpa [B, C, covApply] using h
  ext w
  simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub]
  change φ x ((DE (covApply DE Y B) x X) w) -
      φ x ((DE B x (base Y x X)) w) =
    (CE (covApply CE Y (fun y => A y)) x X) (φ x w) -
      (CE (fun y => A y) x (base Y x X)) (φ x w)
  rw [hDB]
  have hs := congrArg (fun L => L w) (hfirst C x X)
  have hf := congrArg (fun L => L w) (hfirst A x (base Y x X))
  exact congrArg₂ (fun a b : V₂ x => a - b) hs hf


theorem map_rawBundleConnLap_hom_conjugate
    (φ : ∀ x, V₁ x ≃L[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) 1
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (F₁ →L[ℝ] F₂)
        (fun x => V₁ x →L[ℝ] V₂ x))))
    (cov : CovariantDerivative I F₂ V₂) [ContMDiffCovariantDerivative cov ∞]
    (g : SmoothRiemannianMetric I M)
    (A : Cₛ^∞⟮I; F₂ →L[ℝ] F₂, (fun x => V₂ x →L[ℝ] V₂ x)⟯)
    (x : M) :
    (φ x).toContinuousLinearMap.comp
      (rawBundleConnLap g
        (homBundleCovariantDerivativeGen I M F₁ V₁ F₁ V₁
          (pullbackFiberwiseLinearEquiv (fun y => (φ y).toLinearEquiv)
            hφ.clm_bundle_map cov)
          (pullbackFiberwiseLinearEquiv (fun y => (φ y).toLinearEquiv)
            hφ.clm_bundle_map cov))
        (fun y => (φ y).symm.toContinuousLinearMap.comp
          ((A y).comp (φ y).toContinuousLinearMap)) x) =
      (rawBundleConnLap g
        (homBundleCovariantDerivativeGen I M F₂ V₂ F₂ V₂ cov cov) (fun y => A y) x).comp
          (φ x).toContinuousLinearMap := by
  ext w
  simp only [ContinuousLinearMap.comp_apply, rawBundleConnLap_def, _root_.sum_apply,
    sub_apply, map_sum, map_sub]
  apply Finset.sum_congr rfl
  intro i _
  let _ : NeZero (Module.finrank ℝ E) :=
    ⟨Nat.ne_of_gt ((Nat.zero_le i.val).trans_lt i.isLt)⟩
  have h := map_secondCovDeriv_hom_conjugate φ hφ cov (LeviCivita g) A
    ⟨smoothOrthoFrame g x i, smoothOrthoFrame_smooth g x i⟩ x
    (smoothOrthoFrame g x i x)
  simpa only [ContMDiffSection.coeFn_mk, ContinuousLinearMap.comp_apply, sub_apply, map_sub] using
    congrArg (fun L => L w) h

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/Laplacian/PullbackHom.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/AlternatingEndomorphismPullback.lean ======
section


noncomputable section

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F₁ F₂ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, NormedAddCommGroup (V₁ x)] [∀ x, NormedSpace ℝ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ I]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, NormedAddCommGroup (V₂ x)] [∀ x, NormedSpace ℝ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ I]

private instance alternatingModelFiniteDimensional
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (k : ℕ) : FiniteDimensional ℝ (F [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ F)).finiteDimensional_of_finite

namespace CovariantDerivative

theorem alternating_congrLeft
    (φ : ∀ x, V₁ x ≃L[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) 1
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (F₁ →L[ℝ] F₂)
        (fun x => V₁ x →L[ℝ] V₂ x))))
    (cov : CovariantDerivative I F₂ V₂) (k : ℕ)
    {a : ∀ x, V₁ x [⋀^Fin k]→L[ℝ] ℝ} {x : M}
    (ha : MDifferentiableAt I (I.prod 𝓘(ℝ, F₁ [⋀^Fin k]→L[ℝ] ℝ))
      (fun y => (⟨y, a y⟩ : TotalSpace (F₁ [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F₁ V₁ ℝ (Bundle.Trivial M ℝ)))) x)
    (X : TangentSpace I x) :
    alternating cov k
        (fun y => (φ y).continuousAlternatingMapCongrLeft (ι := Fin k) (a y)) x X =
      (φ x).continuousAlternatingMapCongrLeft (ι := Fin k)
        (alternating
          (pullbackFiberwiseLinearEquiv (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map cov)
          k a x X) := by
  let Q := fun y => (φ y).continuousAlternatingMapCongrLeft (ι := Fin k) (F := ℝ)
  have hQ := ContMDiff.alternating_bundle_congrLeft φ hφ k
  have hQa := ((hQ x).mdifferentiableAt (by simp)).clm_bundle_apply ha
  have h := alternating_pullbackFiberwiseLinearEquiv φ hφ cov k hQa X
  change alternating
      (pullbackFiberwiseLinearEquiv (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map cov)
      k (fun y => (Q y (a y)).compContinuousLinearMap (φ y).toContinuousLinearMap) x X =
    (Q x).symm (alternating cov k (fun y => Q y (a y)) x X) at h
  have hcancel : (fun y => (Q y (a y)).compContinuousLinearMap
      (φ y).toContinuousLinearMap) = a := by
    funext y
    exact (Q y).symm_apply_apply (a y)
  rw [hcancel] at h
  exact ((Q x).eq_symm_apply.mp h).symm

theorem alternating_pullback_eq_pullback_congrLeft
    (φ : ∀ x, V₁ x ≃L[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) 1
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (F₁ →L[ℝ] F₂)
        (fun x => V₁ x →L[ℝ] V₂ x))))
    (cov : CovariantDerivative I F₂ V₂) (k : ℕ)
    {a : ∀ x, V₁ x [⋀^Fin k]→L[ℝ] ℝ} {x : M}
    (ha : MDifferentiableAt I (I.prod 𝓘(ℝ, F₁ [⋀^Fin k]→L[ℝ] ℝ))
      (fun y => (⟨y, a y⟩ : TotalSpace (F₁ [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F₁ V₁ ℝ (Bundle.Trivial M ℝ)))) x)
    (X : TangentSpace I x) :
    alternating
        (pullbackFiberwiseLinearEquiv (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map cov)
        k a x X =
      pullbackFiberwiseLinearEquiv
        (fun y => ((φ y).continuousAlternatingMapCongrLeft (ι := Fin k) (F := ℝ)).toLinearEquiv)
        (ContMDiff.alternating_bundle_congrLeft φ hφ k).clm_bundle_map
        (alternating cov k) a x X := by
  let Q := fun y => (φ y).continuousAlternatingMapCongrLeft (ι := Fin k) (F := ℝ)
  change alternating
      (pullbackFiberwiseLinearEquiv (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map cov)
      k a x X = (Q x).symm (alternating cov k (fun y => Q y (a y)) x X)
  exact ((Q x).eq_symm_apply).mpr (alternating_congrLeft φ hφ cov k ha X).symm

end CovariantDerivative

namespace DifferentialGeometry.HomConnectionGen

theorem homBundleCovariantDerivativeGen_alternating_pullback_eq
    (φ : ∀ x, V₁ x ≃L[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) 1
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (F₁ →L[ℝ] F₂)
        (fun x => V₁ x →L[ℝ] V₂ x))))
    (cov : CovariantDerivative I F₂ V₂) (k : ℕ)
    {A : ∀ x, (V₁ x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] V₁ x [⋀^Fin k]→L[ℝ] ℝ}
    {x : M}
    (hA : MDifferentiableAt I
      (I.prod 𝓘(ℝ, (F₁ [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] F₁ [⋀^Fin k]→L[ℝ] ℝ))
      (fun y => (⟨y, A y⟩ : TotalSpace
        ((F₁ [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] F₁ [⋀^Fin k]→L[ℝ] ℝ)
        (fun y => (V₁ y [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] V₁ y [⋀^Fin k]→L[ℝ] ℝ))) x)
    (X : TangentSpace I x) :
    let D := CovariantDerivative.alternating
      (CovariantDerivative.pullbackFiberwiseLinearEquiv
        (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map cov) k
    let P := CovariantDerivative.pullbackFiberwiseLinearEquiv
      (fun y => ((φ y).continuousAlternatingMapCongrLeft (ι := Fin k) (F := ℝ)).toLinearEquiv)
      (ContMDiff.alternating_bundle_congrLeft φ hφ k).clm_bundle_map
      (CovariantDerivative.alternating cov k)
    homBundleCovariantDerivativeGen I M _ _ _ _ D D A x X =
      homBundleCovariantDerivativeGen I M _ _ _ _ P P A x X := by
  dsimp only
  ext a
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := F₁ [⋀^Fin k]→L[ℝ] ℝ)
    (V := Bundle.continuousAlternatingMap ℝ (Fin k) F₁ V₁ ℝ (Bundle.Trivial M ℝ))
    (n := (⊤ : ℕ∞)) x a
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x X
  rw [← hY, ← hZ]
  rw [homBundleCovariantDerivativeGen_apply_of_mdifferentiableAt
      I M _ _ _ _ _ _ A hA Z.mdifferentiableAt Y.mdifferentiableAt,
    homBundleCovariantDerivativeGen_apply_of_mdifferentiableAt
      I M _ _ _ _ _ _ A hA Z.mdifferentiableAt Y.mdifferentiableAt,
    CovariantDerivative.alternating_pullback_eq_pullback_congrLeft φ hφ cov k
      (hA.clm_bundle_apply Y.mdifferentiableAt) (Z x),
    CovariantDerivative.alternating_pullback_eq_pullback_congrLeft φ hφ cov k
      Y.mdifferentiableAt (Z x)]

theorem homBundleCovariantDerivativeGen_alternating_congrLeft
    (φ : ∀ x, V₁ x ≃L[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) 1
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (F₁ →L[ℝ] F₂)
        (fun x => V₁ x →L[ℝ] V₂ x))))
    (cov : CovariantDerivative I F₂ V₂) (k : ℕ) :
    let D := CovariantDerivative.alternating
      (CovariantDerivative.pullbackFiberwiseLinearEquiv
        (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map cov) k
    homBundleCovariantDerivativeGen I M _ _ _ _ D (CovariantDerivative.alternating cov k)
      (fun y => ((φ y).continuousAlternatingMapCongrLeft (ι := Fin k) (F := ℝ)).toContinuousLinearMap) = 0 := by
  dsimp only
  funext x
  apply ContinuousLinearMap.ext
  intro X
  apply ContinuousLinearMap.ext
  intro a
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := F₁ [⋀^Fin k]→L[ℝ] ℝ)
    (V := Bundle.continuousAlternatingMap ℝ (Fin k) F₁ V₁ ℝ (Bundle.Trivial M ℝ))
    (n := (⊤ : ℕ∞)) x a
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x X
  have hQ := ContMDiff.alternating_bundle_congrLeft φ hφ k
  rw [← hY, ← hZ]
  rw [homBundleCovariantDerivativeGen_apply_of_mdifferentiableAt I M _ _ _ _ _ _ _
    ((hQ x).mdifferentiableAt (by simp)) Z.mdifferentiableAt Y.mdifferentiableAt]
  change CovariantDerivative.alternating cov k
      (fun y => (φ y).continuousAlternatingMapCongrLeft (ι := Fin k) (Y y)) x (Z x) -
    (φ x).continuousAlternatingMapCongrLeft (ι := Fin k)
      (CovariantDerivative.alternating
        (CovariantDerivative.pullbackFiberwiseLinearEquiv
          (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map cov) k Y x (Z x)) = 0
  exact sub_eq_zero.mpr
    (CovariantDerivative.alternating_congrLeft φ hφ cov k Y.mdifferentiableAt (Z x))

theorem map_homBundleCovariantDerivativeGen_alternating_conjugate
    (φ : ∀ x, V₁ x ≃L[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) 1
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (F₁ →L[ℝ] F₂)
        (fun x => V₁ x →L[ℝ] V₂ x))))
    (cov : CovariantDerivative I F₂ V₂) (k : ℕ)
    {A : ∀ x, (V₂ x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] V₂ x [⋀^Fin k]→L[ℝ] ℝ}
    {x : M}
    (hA : MDifferentiableAt I
      (I.prod 𝓘(ℝ, (F₂ [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] F₂ [⋀^Fin k]→L[ℝ] ℝ))
      (fun y => (⟨y, A y⟩ : TotalSpace
        ((F₂ [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] F₂ [⋀^Fin k]→L[ℝ] ℝ)
        (fun y => (V₂ y [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] V₂ y [⋀^Fin k]→L[ℝ] ℝ))) x)
    (X : TangentSpace I x) :
    let Q := fun y => (φ y).continuousAlternatingMapCongrLeft (ι := Fin k) (F := ℝ)
    let D := CovariantDerivative.alternating
      (CovariantDerivative.pullbackFiberwiseLinearEquiv
        (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map cov) k
    let C := CovariantDerivative.alternating cov k
    (Q x).toContinuousLinearMap.comp
        (homBundleCovariantDerivativeGen I M _ _ _ _ D D
          (fun y => (Q y).symm.toContinuousLinearMap.comp
            ((A y).comp (Q y).toContinuousLinearMap)) x X) =
      (homBundleCovariantDerivativeGen I M _ _ _ _ C C A x X).comp
        (Q x).toContinuousLinearMap := by
  let Q := fun y => (φ y).continuousAlternatingMapCongrLeft (ι := Fin k) (F := ℝ)
  let _ : CompleteSpace (F₁ [⋀^Fin k]→L[ℝ] ℝ) := FiniteDimensional.complete ℝ _
  have hQ := ContMDiff.alternating_bundle_congrLeft φ hφ k
  have hQinv : ContMDiff I
      (I.prod 𝓘(ℝ, (F₂ [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] F₁ [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y => (⟨y, (Q y).symm.toContinuousLinearMap⟩ : TotalSpace
        ((F₂ [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] F₁ [⋀^Fin k]→L[ℝ] ℝ)
        (fun y => (V₂ y [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] V₁ y [⋀^Fin k]→L[ℝ] ℝ))) := by
    simpa only [ContinuousLinearMap.inverse_equiv] using
      hQ.clm_bundle_inverse (fun _ => ContinuousLinearMap.isInvertible_equiv)
  have hB := ((hQinv x).mdifferentiableAt (by simp)).clm_bundle_comp
    (hA.clm_bundle_comp ((hQ x).mdifferentiableAt (by simp)))
  have heq := homBundleCovariantDerivativeGen_alternating_pullback_eq φ hφ cov k hB X
  have h := map_homBundleCovariantDerivativeGen_conjugate Q hQ
    (CovariantDerivative.alternating cov k) hA X
  exact (congrArg ((Q x).toContinuousLinearMap.comp) heq).trans h

end DifferentialGeometry.HomConnectionGen

namespace DifferentialGeometry.Geometry.Connection

open CovariantDerivative
open DifferentialGeometry.HomConnectionGen
open DifferentialGeometry.Geometry.Curvature (covApply)

theorem map_secondCovDeriv_hom_alternating_conjugate
    (φ : ∀ x, V₁ x ≃L[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) 1
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (F₁ →L[ℝ] F₂)
        (fun x => V₁ x →L[ℝ] V₂ x))))
    (cov : CovariantDerivative I F₂ V₂) [ContMDiffCovariantDerivative cov ∞]
    (base : CovariantDerivative I E (TangentSpace I : M → Type _)) (k : ℕ)
    (A : ContMDiffSection I
      ((F₂ [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] F₂ [⋀^Fin k]→L[ℝ] ℝ) ∞
      (fun y => (V₂ y [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] V₂ y [⋀^Fin k]→L[ℝ] ℝ))
    (Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (x : M) (X : TangentSpace I x) :
    let Q := fun y => (φ y).continuousAlternatingMapCongrLeft (ι := Fin k) (F := ℝ)
    let D := alternating
      (pullbackFiberwiseLinearEquiv (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map cov) k
    let C := alternating cov k
    let DE := homBundleCovariantDerivativeGen I M _ _ _ _ D D
    let CE := homBundleCovariantDerivativeGen I M _ _ _ _ C C
    let B := fun y => (Q y).symm.toContinuousLinearMap.comp
      ((A y).comp (Q y).toContinuousLinearMap)
    (Q x).toContinuousLinearMap.comp
        (DE (covApply DE Y B) x X - DE B x (base Y x X)) =
      (CE (covApply CE Y (fun y => A y)) x X -
        CE (fun y => A y) x (base Y x X)).comp (Q x).toContinuousLinearMap := by
  let Q := fun y => (φ y).continuousAlternatingMapCongrLeft (ι := Fin k) (F := ℝ)
  let D := alternating
    (pullbackFiberwiseLinearEquiv (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map cov) k
  let C := alternating cov k
  let DE := homBundleCovariantDerivativeGen I M _ _ _ _ D D
  let CE := homBundleCovariantDerivativeGen I M _ _ _ _ C C
  let B := fun y => (Q y).symm.toContinuousLinearMap.comp
    ((A y).comp (Q y).toContinuousLinearMap)
  let T : ContMDiffSection I
      ((F₂ [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] F₂ [⋀^Fin k]→L[ℝ] ℝ) ∞
      (fun y => (V₂ y [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] V₂ y [⋀^Fin k]→L[ℝ] ℝ) :=
    ⟨covApply CE Y (fun y => A y), contMDiffOn_univ.mp
      (Curvature.covApply_contMDiffOn (cov := CE) Y.contMDiff
        (by simpa using A.contMDiff))⟩
  have hfirst (S : ContMDiffSection I
      ((F₂ [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] F₂ [⋀^Fin k]→L[ℝ] ℝ) ∞
      (fun y => (V₂ y [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] V₂ y [⋀^Fin k]→L[ℝ] ℝ))
      (y : M) (v : TangentSpace I y) :
      (Q y).toContinuousLinearMap.comp
          (DE (fun z => (Q z).symm.toContinuousLinearMap.comp
            ((S z).comp (Q z).toContinuousLinearMap)) y v) =
        (CE (fun z => S z) y v).comp (Q y).toContinuousLinearMap :=
    map_homBundleCovariantDerivativeGen_alternating_conjugate φ hφ cov k
      S.mdifferentiableAt v
  have hDB : covApply DE Y B = fun y => (Q y).symm.toContinuousLinearMap.comp
      ((T y).comp (Q y).toContinuousLinearMap) := by
    funext y
    apply ContinuousLinearMap.ext
    intro a
    apply (Q y).injective
    have h := congrArg (fun L => L a) (hfirst A y (Y y))
    change Q y (DE B y (Y y) a) = Q y ((Q y).symm (T y (Q y a)))
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact h
  change (Q x).toContinuousLinearMap.comp
      (DE (covApply DE Y B) x X - DE B x (base Y x X)) = _
  rw [hDB]
  apply ContinuousLinearMap.ext
  intro a
  simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub]
  exact congrArg₂ (fun u v => u - v)
    (congrArg (fun L => L a) (hfirst T x X))
    (congrArg (fun L => L a) (hfirst A x (base Y x X)))

theorem map_rawBundleConnLap_hom_alternating_conjugate
    (φ : ∀ x, V₁ x ≃L[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) 1
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (F₁ →L[ℝ] F₂)
        (fun x => V₁ x →L[ℝ] V₂ x))))
    (cov : CovariantDerivative I F₂ V₂) [ContMDiffCovariantDerivative cov ∞]
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (A : ContMDiffSection I
      ((F₂ [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] F₂ [⋀^Fin k]→L[ℝ] ℝ) ∞
      (fun y => (V₂ y [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] V₂ y [⋀^Fin k]→L[ℝ] ℝ))
    (x : M) :
    let Q := fun y => (φ y).continuousAlternatingMapCongrLeft (ι := Fin k) (F := ℝ)
    let D := alternating
      (pullbackFiberwiseLinearEquiv (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map cov) k
    let C := alternating cov k
    (Q x).toContinuousLinearMap.comp
        (rawBundleConnLap g (homBundleCovariantDerivativeGen I M _ _ _ _ D D)
          (fun y => (Q y).symm.toContinuousLinearMap.comp
            ((A y).comp (Q y).toContinuousLinearMap)) x) =
      (rawBundleConnLap g (homBundleCovariantDerivativeGen I M _ _ _ _ C C)
        (fun y => A y) x).comp (Q x).toContinuousLinearMap := by
  dsimp only
  apply ContinuousLinearMap.ext
  intro a
  simp only [ContinuousLinearMap.comp_apply, rawBundleConnLap_def, _root_.sum_apply,
    sub_apply, map_sum, map_sub]
  apply Finset.sum_congr rfl
  intro i _
  let _ : NeZero (Module.finrank ℝ E) :=
    ⟨Nat.ne_of_gt ((Nat.zero_le i.val).trans_lt i.isLt)⟩
  have h := map_secondCovDeriv_hom_alternating_conjugate φ hφ cov (LeviCivita g) k A
    ⟨smoothOrthoFrame g x i, smoothOrthoFrame_smooth g x i⟩ x
    (smoothOrthoFrame g x i x)
  simpa only [ContMDiffSection.coeFn_mk, ContinuousLinearMap.comp_apply, sub_apply, map_sub] using
    congrArg (fun L => L a) h

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/AlternatingEndomorphismPullback.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/SubbundlePullback.lean ======
section


noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, NormedAddCommGroup (V₁ x)] [∀ x, NormedSpace ℝ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ I]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, NormedAddCommGroup (V₂ x)] [∀ x, NormedSpace ℝ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ I]

omit [FiniteDimensional ℝ F₂] [ContMDiffVectorBundle ∞ F₁ V₁ I]
    [ContMDiffVectorBundle ∞ F₂ V₂ I] in
theorem isCovariantlyInvariantSubmoduleFamily_map
    (φ : ∀ x, V₁ x ≃L[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) ∞
      (fun x => TotalSpace.mk' (F₁ →L[ℝ] F₂) x (φ x).toContinuousLinearMap))
    (D : CovariantDerivative I F₁ V₁) (C : CovariantDerivative I F₂ V₂)
    (hcomm : ∀ (u : Cₛ^∞⟮I; F₁, V₁⟯) (x : M) (X : TangentSpace I x),
      C (fun y => φ y (u y)) x X = φ x (D u x X))
    (S : ∀ x, Submodule ℝ (V₁ x))
    (hS : IsCovariantlyInvariantSubmoduleFamily D S) :
    IsCovariantlyInvariantSubmoduleFamily C (fun x => (S x).map (φ x).toLinearMap) := by
  have hφinv := hφ.clm_bundle_inverse (fun _ => ContinuousLinearMap.isInvertible_equiv)
  simp only [ContinuousLinearMap.inverse_equiv] at hφinv
  intro v U hU hv x hx X
  let u : Cₛ^∞⟮I; F₁, V₁⟯ :=
    ⟨fun y => (φ y).symm (v y), hφinv.clm_bundle_apply v.contMDiff⟩
  have hu : ∀ y ∈ U, u y ∈ S y := by
    intro y hy
    obtain ⟨w, hw, heq⟩ := hv y hy
    change (φ y).symm (v y) ∈ S y
    change φ y w = v y at heq
    rw [← heq, ContinuousLinearEquiv.symm_apply_apply]
    exact hw
  have hDu := hS u U hU hu x hx X
  refine ⟨D u x X, hDu, ?_⟩
  have hmap : (fun y => φ y (u y)) = v := by
    funext y
    exact (φ y).apply_symm_apply (v y)
  exact (hcomm u x X).symm.trans (congrArg (fun v => C v x X) hmap)

omit [FiniteDimensional ℝ F₂] [ContMDiffVectorBundle ∞ F₁ V₁ I]
    [ContMDiffVectorBundle ∞ F₂ V₂ I] in
theorem isCovariantlyInvariantSubmoduleFamily_map_iff
    (φ : ∀ x, V₁ x ≃L[ℝ] V₂ x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) ∞
      (fun x => TotalSpace.mk' (F₁ →L[ℝ] F₂) x (φ x).toContinuousLinearMap))
    (D : CovariantDerivative I F₁ V₁) (C : CovariantDerivative I F₂ V₂)
    (hcomm : ∀ (u : Cₛ^∞⟮I; F₁, V₁⟯) (x : M) (X : TangentSpace I x),
      C (fun y => φ y (u y)) x X = φ x (D u x X))
    (S : ∀ x, Submodule ℝ (V₁ x))
    : IsCovariantlyInvariantSubmoduleFamily C (fun x => (S x).map (φ x).toLinearMap) ↔
      IsCovariantlyInvariantSubmoduleFamily D S := by
  constructor
  · intro hS u U hU hu x hx X
    let v : Cₛ^∞⟮I; F₂, V₂⟯ := ⟨fun y => φ y (u y), hφ.clm_bundle_apply u.contMDiff⟩
    have hv : ∀ y ∈ U, v y ∈ (S y).map (φ y).toLinearMap := by
      intro y hy
      exact ⟨u y, hu y hy, rfl⟩
    obtain ⟨w, hw, heq⟩ := hS v U hU hv x hx X
    change φ x w = C (fun y => φ y (u y)) x X at heq
    rw [hcomm] at heq
    exact (φ x).injective heq ▸ hw
  · exact isCovariantlyInvariantSubmoduleFamily_map φ hφ D C hcomm S

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/SubbundlePullback.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/MetricCompatibility/ExteriorSubmodule.lean ======
section


noncomputable section

open Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

theorem isCovariantlyInvariantSubmoduleFamily_musical_iff
    (cov : CovariantDerivative I F V) (hcov : cov.IsMetricCompatible)
    (k : ℕ) (S : ∀ x, Submodule ℝ (⋀[ℝ]^k (V x))) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := Bundle.ExteriorPower.totalSpaceTopology F V k
    letI := Bundle.ExteriorPower.fiberBundle F V k
    letI := Bundle.ExteriorPower.vector_bundle F V k
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V k
    IsCovariantlyInvariantSubmoduleFamily (CovariantDerivative.alternating cov k)
      (fun x => (S x).map (exteriorPower.musicalEquiv (E := V x) k).toLinearMap) ↔
    IsCovariantlyInvariantSubmoduleFamily (cov.exteriorPower k) S := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := Bundle.ExteriorPower.totalSpaceTopology F V k
  let := Bundle.ExteriorPower.fiberBundle F V k
  let := Bundle.ExteriorPower.vector_bundle F V k
  let := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V k
  have hmus := Bundle.ExteriorPower.contMDiff_musicalEquiv (IB := I) (n := ∞) F V k
  apply isCovariantlyInvariantSubmoduleFamily_map_iff
    (fun x => exteriorPower.musicalEquiv (E := V x) k) hmus
    (cov.exteriorPower k) (CovariantDerivative.alternating cov k) ?_ S
  intro u x X
  exact (hcov.exteriorPower_musicalEquiv k u x X u.mdifferentiableAt).symm

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, NormedSpace ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

theorem isCovariantlyInvariantSubmoduleFamily_musical_pullback
    (cov : CovariantDerivative I G W)
    (ι : ∀ x, V x ≃L[ℝ] W x)
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] G) x (ι x).toContinuousLinearMap))
    (k : ℕ) (S : ∀ x, Submodule ℝ (⋀[ℝ]^k (V x))) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := Bundle.ExteriorPower.totalSpaceTopology F V k
    letI := Bundle.ExteriorPower.fiberBundle F V k
    letI := Bundle.ExteriorPower.vector_bundle F V k
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V k
    let D := CovariantDerivative.pullbackFiberwiseLinearEquiv
      (fun x => (ι x).toLinearEquiv) (hι.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).clm_bundle_map
      cov
    D.IsMetricCompatible →
    IsCovariantlyInvariantSubmoduleFamily (D.exteriorPower k) S →
    IsCovariantlyInvariantSubmoduleFamily (CovariantDerivative.alternating cov k)
      (fun x => (S x).map
        (((exteriorPower.musicalEquiv (E := V x) k).trans
          ((ι x).continuousAlternatingMapCongrLeft (ι := Fin k))).toLinearMap)) := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := Bundle.ExteriorPower.totalSpaceTopology F V k
  let := Bundle.ExteriorPower.fiberBundle F V k
  let := Bundle.ExteriorPower.vector_bundle F V k
  let := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V k
  intro D hD hS
  let e := fun x => (exteriorPower.musicalEquiv (E := V x) k).trans
    ((ι x).continuousAlternatingMapCongrLeft (ι := Fin k))
  have hmus := Bundle.ExteriorPower.contMDiff_musicalEquiv (IB := I) (n := ∞) F V k
  have hcongr := ContMDiff.alternating_bundle_congrLeft ι hι k
  have he : ContMDiff I (I.prod 𝓘(ℝ, (⋀[ℝ]^k F) →L[ℝ] G [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' ((⋀[ℝ]^k F) →L[ℝ] G [⋀^Fin k]→L[ℝ] ℝ) x
        (e x).toContinuousLinearMap) := hcongr.clm_bundle_comp hmus
  apply isCovariantlyInvariantSubmoduleFamily_map e he (D.exteriorPower k)
    (CovariantDerivative.alternating cov k) ?_ S hS
  intro u x X
  have hmu := hmus.clm_bundle_apply u.contMDiff
  have h := CovariantDerivative.alternating_congrLeft ι
    (hι.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)) cov k
    (hmu.mdifferentiableAt (by simp)) X
  have hm := hD.exteriorPower_musicalEquiv k u x X u.mdifferentiableAt
  exact h.trans (congrArg ((ι x).continuousAlternatingMapCongrLeft (ι := Fin k)) hm.symm)

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/MetricCompatibility/ExteriorSubmodule.lean ======
