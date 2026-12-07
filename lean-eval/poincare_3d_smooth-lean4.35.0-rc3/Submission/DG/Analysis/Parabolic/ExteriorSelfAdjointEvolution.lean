-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/InjectiveDerivative.lean, DifferentialGeometry/Geometry/Connection/SelfAdjointRestriction.lean, DifferentialGeometry/Geometry/Connection/Laplacian/SubbundleRestriction.lean, DifferentialGeometry/Geometry/Connection/Hessian/Restriction.lean, DifferentialGeometry/Geometry/Connection/Laplacian/SelfAdjointRestriction.lean, DifferentialGeometry/Analysis/Parabolic/SelfAdjointEvolution.lean, DifferentialGeometry/Analysis/Parabolic/ExteriorSelfAdjointEvolution.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Submission.DG.Geometry.Metric.SelfAdjointSubbundle
import Submission.DG.Geometry.Connection.SubbundleRestriction
import Submission.DG.Geometry.Connection.HomBundle.Basic
import Submission.DG.Geometry.Connection.Laplacian.VectorBundle
import Submission.DG.Geometry.Connection.Hessian
import Submission.DG.Geometry.Connection.MetricCompatibility.ExteriorPower

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/InjectiveDerivative.lean ======
section


set_option autoImplicit false

theorem ContinuousLinearMap.hasDerivWithinAt_of_injective
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (A : E →L[𝕜] F) (hA : Function.Injective A)
    {f : 𝕜 → E} {f' : E} {s : Set 𝕜} {x : 𝕜}
    (hf : HasDerivWithinAt (fun t => A (f t)) (A f') s x) : HasDerivWithinAt f f' s x := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective A.toLinearMap
    (LinearMap.ker_eq_bot_of_injective hA)
  have h := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt x hf
  have hLA (v : E) : L (A v) = v := LinearMap.congr_fun hL v
  simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', hLA] using h

theorem ContinuousLinearMap.hasDerivWithinAt_comp_iff_of_injective
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (A : E →L[𝕜] F) (hA : Function.Injective A)
    {f : 𝕜 → E} {f' : E} {s : Set 𝕜} {x : 𝕜} :
    HasDerivWithinAt (fun t => A (f t)) (A f') s x ↔ HasDerivWithinAt f f' s x := by
  exact ⟨A.hasDerivWithinAt_of_injective hA, fun h =>
    A.hasFDerivAt.comp_hasDerivWithinAt x h⟩

theorem ContinuousLinearMap.hasDerivAt_comp_iff_of_injective
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (A : E →L[𝕜] F) (hA : Function.Injective A)
    {f : 𝕜 → E} {f' : E} {x : 𝕜} :
    HasDerivAt (fun t => A (f t)) (A f') x ↔ HasDerivAt f f' x := by
  rw [← hasDerivWithinAt_univ, ← hasDerivWithinAt_univ]
  exact A.hasDerivWithinAt_comp_iff_of_injective hA
end
-- ====== end DifferentialGeometry/Analysis/Calculus/InjectiveDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/SelfAdjointRestriction.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
variable [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
variable [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
variable [IsContMDiffRiemannianBundle I ∞ F V]

namespace CovariantDerivative

def selfAdjoint
    (cov : CovariantDerivative I F V) (hcov : cov.IsMetricCompatible) :
    let S := Bundle.selfAdjointSubbundle (I := I) (F := F) (V := V) (n := ∞)
    letI := S.totalSpaceTopology
    letI := S.fiberBundle
    CovariantDerivative I (Fin S.rank → ℝ) (fun x => S.fiber x) := by
  let S := Bundle.selfAdjointSubbundle (I := I) (F := F) (V := V) (n := ∞)
  letI := S.totalSpaceTopology
  letI := S.fiberBundle
  exact (DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov)
    |>.restrict S
      (DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen_isCovariantlyInvariant_selfAdjoint
        cov hcov)

theorem selfAdjoint_subtypeVal
    (cov : CovariantDerivative I F V) (hcov : cov.IsMetricCompatible) :
    let S := Bundle.selfAdjointSubbundle (I := I) (F := F) (V := V) (n := ∞)
    letI := S.totalSpaceTopology
    letI := S.fiberBundle
    ∀ (A : Cₛ^∞⟮I; Fin S.rank → ℝ, fun x => S.fiber x⟯)
      (x : M) (v : TangentSpace I x),
      (cov.selfAdjoint hcov A x v : V x →L[ℝ] V x) =
        DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov
          (fun y => (A y : V y →L[ℝ] V y)) x v := by
  let S := Bundle.selfAdjointSubbundle (I := I) (F := F) (V := V) (n := ∞)
  let _ := S.totalSpaceTopology
  let _ := S.fiberBundle
  exact (DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov)
    |>.restrict_subtypeVal S
      (DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen_isCovariantlyInvariant_selfAdjoint
        cov hcov)

theorem contMDiff_selfAdjoint
    (cov : CovariantDerivative I F V) (hcov : cov.IsMetricCompatible)
    [ContMDiffCovariantDerivative cov ∞] :
    let S := Bundle.selfAdjointSubbundle (I := I) (F := F) (V := V) (n := ∞)
    letI := S.totalSpaceTopology
    letI := S.fiberBundle
    letI := S.vector_bundle
    ContMDiffCovariantDerivative (cov.selfAdjoint hcov) ∞ := by
  let S := Bundle.selfAdjointSubbundle (I := I) (F := F) (V := V) (n := ∞)
  let _ := S.totalSpaceTopology
  let _ := S.fiberBundle
  let _ := S.vector_bundle
  exact (DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov)
    |>.contMDiff_restrict S
      (DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen_isCovariantlyInvariant_selfAdjoint
        cov hcov) inferInstance

end CovariantDerivative
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/SelfAdjointRestriction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/Laplacian/SubbundleRestriction.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle CovariantDerivative
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

namespace DifferentialGeometry.Geometry.Connection

theorem rawBundleConnLap_restrict_subtypeVal
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V) [hcov : ContMDiffCovariantDerivative cov ∞]
    (S : ContMDiffVectorSubbundle (I := I) (F := F) (V := V) (n := ∞))
    (hS : IsCovariantlyInvariantSubmoduleFamily cov S.fiber) :
    letI := S.totalSpaceTopology
    letI := S.fiberBundle
    ∀ (σ : Cₛ^∞⟮I; Fin S.rank → ℝ, fun x => S.fiber x⟯) (x : M),
      (rawBundleConnLap g (cov.restrict S hS) σ x : V x) =
        rawBundleConnLap g cov (fun y => (σ y : V y)) x := by
  let _ := S.totalSpaceTopology
  let _ := S.fiberBundle
  let _ := S.vector_bundle
  let _ := S.contMDiffVectorBundle
  intro σ x
  have hD := cov.contMDiff_restrict S hS hcov
  have hDσ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] (Fin S.rank → ℝ))) ∞
      (fun y => TotalSpace.mk' (E →L[ℝ] (Fin S.rank → ℝ)) y (cov.restrict S hS σ y)) :=
    contMDiffOn_univ.mp (hD.contMDiff.contMDiff (by simpa using σ.contMDiff.contMDiffOn))
  rw [rawBundleConnLap_def, rawBundleConnLap_def, Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro i hi
  let _ : NeZero (Module.finrank ℝ E) :=
    ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
  let Z : Cₛ^∞⟮I; E, TangentSpace I⟯ :=
    ⟨smoothOrthoFrame g x i, smoothOrthoFrame_smooth g x i⟩
  let η : Cₛ^∞⟮I; Fin S.rank → ℝ, fun x => S.fiber x⟯ :=
    ⟨fun y => cov.restrict S hS σ y (Z y), hDσ.clm_bundle_apply Z.contMDiff⟩
  have hη : (fun y => (η y : V y)) =
      fun y => cov (fun z => (σ z : V z)) y (Z y) := by
    funext y
    exact cov.restrict_subtypeVal S hS σ y (Z y)
  rw [Submodule.coe_sub]
  change (cov.restrict S hS η x (Z x) : V x) -
    (cov.restrict S hS σ x (LeviCivita g Z x (Z x)) : V x) = _
  rw [cov.restrict_subtypeVal S hS η, cov.restrict_subtypeVal S hS σ, hη]
  rfl

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/Laplacian/SubbundleRestriction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/Hessian/Restriction.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

namespace CovariantDerivative

theorem restrict_hessian_subtypeVal
    (cov : CovariantDerivative I F V) [hcov : ContMDiffCovariantDerivative cov ∞]
    (S : ContMDiffVectorSubbundle (I := I) (F := F) (V := V) (n := ∞))
    (hS : DifferentialGeometry.Geometry.Connection.IsCovariantlyInvariantSubmoduleFamily cov S.fiber)
    (base : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    letI := S.totalSpaceTopology
    letI := S.fiberBundle
    letI := S.vector_bundle
    ∀ (σ : Cₛ^∞⟮I; Fin S.rank → ℝ, fun x => S.fiber x⟯)
      (x : M) (X Y : TangentSpace I x),
      ((cov.restrict S hS).hessian base σ x X Y : V x) =
        cov.hessian base (fun y => (σ y : V y)) x X Y := by
  let _ := S.totalSpaceTopology
  let _ := S.fiberBundle
  let _ := S.vector_bundle
  let _ := S.contMDiffVectorBundle
  intro σ x X Y
  let D := cov.restrict S hS
  have hD : ContMDiffCovariantDerivative D ∞ := cov.contMDiff_restrict S hS hcov
  let τ : Cₛ^∞⟮I; F, V⟯ :=
    ⟨fun y => (σ y : V y), (S.contMDiff_section_iff σ).mp σ.contMDiff⟩
  have hDσ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] (Fin S.rank → ℝ))) ∞
      (fun y => TotalSpace.mk' (E →L[ℝ] (Fin S.rank → ℝ)) y (D σ y)) :=
    contMDiffOn_univ.mp (hD.contMDiff.contMDiff (by simpa using σ.contMDiff.contMDiffOn))
  have hDτ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun y => TotalSpace.mk' (E →L[ℝ] F) y (cov τ y)) :=
    contMDiffOn_univ.mp (hcov.contMDiff.contMDiff (by simpa using τ.contMDiff.contMDiffOn))
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x Y
  let η : Cₛ^∞⟮I; Fin S.rank → ℝ, fun x => S.fiber x⟯ :=
    ⟨fun y => D σ y (Z y), hDσ.clm_bundle_apply Z.contMDiff⟩
  have hη : (fun y => (η y : V y)) = fun y => cov τ y (Z y) := by
    funext y
    exact cov.restrict_subtypeVal S hS σ y (Z y)
  change (D.hessian base σ x X Y : V x) = cov.hessian base τ x X Y
  rw [← hZ, D.hessian_apply base (hDσ.mdifferentiableAt (by simp)) Z.mdifferentiableAt,
    cov.hessian_apply base (hDτ.mdifferentiableAt (by simp)) Z.mdifferentiableAt,
    Submodule.coe_sub]
  change (D η x X : V x) - (D σ x (base Z x X) : V x) = _
  rw [cov.restrict_subtypeVal S hS η, cov.restrict_subtypeVal S hS σ, hη]
  rfl

end CovariantDerivative
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/Hessian/Restriction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/Laplacian/SelfAdjointRestriction.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
variable [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
variable [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
variable [IsContMDiffRiemannianBundle I ∞ F V]

namespace CovariantDerivative

theorem selfAdjoint_hessian_subtypeVal
    (cov : CovariantDerivative I F V) (hcov : cov.IsMetricCompatible)
    [ContMDiffCovariantDerivative cov ∞]
    (base : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    let S := Bundle.selfAdjointSubbundle (I := I) (F := F) (V := V) (n := ∞)
    letI := S.totalSpaceTopology
    letI := S.fiberBundle
    letI := S.vector_bundle
    ∀ (A : Cₛ^∞⟮I; Fin S.rank → ℝ, fun x => S.fiber x⟯)
      (x : M) (X Y : TangentSpace I x),
      ((cov.selfAdjoint hcov).hessian base A x X Y : V x →L[ℝ] V x) =
        (DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen
          I M F V F V cov cov).hessian base (fun y => (A y : V y →L[ℝ] V y)) x X Y := by
  let S := Bundle.selfAdjointSubbundle (I := I) (F := F) (V := V) (n := ∞)
  let _ := S.totalSpaceTopology
  let _ := S.fiberBundle
  let _ := S.vector_bundle
  exact (DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov)
    |>.restrict_hessian_subtypeVal S
      (DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen_isCovariantlyInvariant_selfAdjoint
        cov hcov) base

end CovariantDerivative

namespace DifferentialGeometry.Geometry.Connection

theorem rawBundleConnLap_selfAdjoint_subtypeVal
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V) (hcov : cov.IsMetricCompatible)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] :
    let S := Bundle.selfAdjointSubbundle (I := I) (F := F) (V := V) (n := ∞)
    letI := S.totalSpaceTopology
    letI := S.fiberBundle
    ∀ (A : Cₛ^∞⟮I; Fin S.rank → ℝ, fun x => S.fiber x⟯) (x : M),
      (rawBundleConnLap g (cov.selfAdjoint hcov) A x : V x →L[ℝ] V x) =
        rawBundleEndomorphismConnLap g cov (fun y => (A y : V y →L[ℝ] V y)) x := by
  let S := Bundle.selfAdjointSubbundle (I := I) (F := F) (V := V) (n := ∞)
  let _ := S.totalSpaceTopology
  let _ := S.fiberBundle
  exact rawBundleConnLap_restrict_subtypeVal g
    (HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov) S
    (HomConnectionGen.homBundleCovariantDerivativeGen_isCovariantlyInvariant_selfAdjoint cov hcov)

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/Laplacian/SelfAdjointRestriction.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/SelfAdjointEvolution.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

theorem hasDerivWithinAt_selfAdjoint_of_subtype
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible) :
    let S := selfAdjointSubbundle (I := I) (F := F) (V := V) (n := ∞)
    letI := S.totalSpaceTopology
    letI := S.fiberBundle
    ∀ (A : ℝ → ∀ y, S.fiber y) (t : ℝ),
      ContMDiff I (I.prod 𝓘(ℝ, Fin S.rank → ℝ)) ∞
        (fun y => TotalSpace.mk' (Fin S.rank → ℝ) y (A t y)) →
      ∀ (x : M) (Q : S.fiber x) (J : Set ℝ),
      HasDerivWithinAt (fun s => (A s x : V x →L[ℝ] V x))
        (rawBundleEndomorphismConnLap g cov (fun y => (A t y : V y →L[ℝ] V y)) x +
          (Q : V x →L[ℝ] V x)) J t →
      HasDerivWithinAt (fun s => A s x)
        (rawBundleConnLap g (cov.selfAdjoint hcov) (A t) x + Q) J t := by
  dsimp only
  let S := selfAdjointSubbundle (I := I) (F := F) (V := V) (n := ∞)
  let := S.totalSpaceTopology
  let := S.fiberBundle
  intro A t hA x Q J hd
  let : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  let At : Cₛ^∞⟮I; Fin S.rank → ℝ, fun y => S.fiber y⟯ := ⟨A t, hA⟩
  have hlap := rawBundleConnLap_selfAdjoint_subtypeVal g cov hcov At x
  apply (S.fiber x).subtypeL.hasDerivWithinAt_of_injective Subtype.val_injective
  convert hd using 1 <;> try rfl
  rw [map_add]
  exact congrArg (fun R : V x →L[ℝ] V x => R + (Q : V x →L[ℝ] V x)) hlap

end CovariantDerivative
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/SelfAdjointEvolution.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/ExteriorSelfAdjointEvolution.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Bundle Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

theorem IsMetricCompatible.hasDerivWithinAt_exteriorPower_selfAdjoint
    {cov : CovariantDerivative I F V}
    [ContMDiffCovariantDerivative cov ∞] (hc : cov.IsMetricCompatible)
    (g : SmoothRiemannianMetric I M) (k : ℕ) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    letI := Bundle.ExteriorPower.totalSpaceTopology F V k
    letI := Bundle.ExteriorPower.fiberBundle F V k
    letI := Bundle.ExteriorPower.vector_bundle F V k
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V k
    letI := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V k
    let S := selfAdjointSubbundle (I := I) (F := ⋀[ℝ]^k F)
      (V := fun y => ⋀[ℝ]^k (V y)) (n := ∞)
    letI := S.totalSpaceTopology
    letI := S.fiberBundle
    ∀ (A : ℝ → ∀ y, S.fiber y) (t : ℝ),
      ContMDiff I (I.prod 𝓘(ℝ, Fin S.rank → ℝ)) ∞
        (fun y => TotalSpace.mk' (Fin S.rank → ℝ) y (A t y)) →
      ∀ (x : M) (Q : S.fiber x) (J : Set ℝ),
      HasDerivWithinAt (fun s => (A s x : (⋀[ℝ]^k (V x)) →L[ℝ] ⋀[ℝ]^k (V x)))
        (rawBundleEndomorphismConnLap g (cov.exteriorPower k)
          (fun y => (A t y : (⋀[ℝ]^k (V y)) →L[ℝ] ⋀[ℝ]^k (V y))) x +
          (Q : (⋀[ℝ]^k (V x)) →L[ℝ] ⋀[ℝ]^k (V x))) J t →
      HasDerivWithinAt (fun s => A s x)
        (rawBundleConnLap (F := Fin S.rank → ℝ) (V := fun y => S.fiber y) g
          ((cov.exteriorPower k).selfAdjoint (F := ⋀[ℝ]^k F)
            (V := fun y => ⋀[ℝ]^k (V y)) (hc.exteriorPower k)) (A t) x + Q) J t := by
  dsimp only
  let : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let := Bundle.ExteriorPower.totalSpaceTopology F V k
  let := Bundle.ExteriorPower.fiberBundle F V k
  let := Bundle.ExteriorPower.vector_bundle F V k
  let := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V k
  let := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V k
  let : ContMDiffCovariantDerivative (cov.exteriorPower k) ∞ := cov.exteriorPower_contMDiff k
  exact hasDerivWithinAt_selfAdjoint_of_subtype
    (F := ⋀[ℝ]^k F) (V := fun y => ⋀[ℝ]^k (V y)) g (cov.exteriorPower k)
    (hc.exteriorPower k)

end CovariantDerivative
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/ExteriorSelfAdjointEvolution.lean ======
