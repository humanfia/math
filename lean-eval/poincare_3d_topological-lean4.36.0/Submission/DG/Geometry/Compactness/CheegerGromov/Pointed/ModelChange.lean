-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/ModelChange.lean, DifferentialGeometry/Topology/Manifold/ModelChangeRoundtrip.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/ModelChange.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Submission.DG.Topology.Manifold.ModelWithCorners
import Mathlib.Geometry.Manifold.Diffeomorph
import Submission.DG.Geometry.Metric.ModelChange
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps
import Submission.DG.Bundle.FiberBundleHausdorff

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/ModelChange.lean ======
section

open scoped Manifold ContDiff
namespace PartialDiffeomorph
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : WithTop ℕ∞}
def transContinuousLinearEquiv (Phi : PartialDiffeomorph I J M N n)
    (e : E ≃L[𝕜] E') (f : F ≃L[𝕜] F') :
    PartialDiffeomorph (I.transContinuousLinearEquiv e) (J.transContinuousLinearEquiv f) M N n where
  toPartialEquiv := Phi.toPartialEquiv
  open_source := Phi.open_source
  open_target := Phi.open_target
  contMDiffOn_toFun := by simpa only [ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_left,
    ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_right] using Phi.contMDiffOn_toFun
  contMDiffOn_invFun := by simpa only [ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_left,
    ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_right] using Phi.contMDiffOn_invFun
@[simp] theorem transContinuousLinearEquiv_source (Phi : PartialDiffeomorph I J M N n)
    (e : E ≃L[𝕜] E') (f : F ≃L[𝕜] F') :
    (Phi.transContinuousLinearEquiv e f).source = Phi.source := rfl
@[simp] theorem transContinuousLinearEquiv_target (Phi : PartialDiffeomorph I J M N n)
    (e : E ≃L[𝕜] E') (f : F ≃L[𝕜] F') :
    (Phi.transContinuousLinearEquiv e f).target = Phi.target := rfl
@[simp] theorem transContinuousLinearEquiv_apply (Phi : PartialDiffeomorph I J M N n)
    (e : E ≃L[𝕜] E') (f : F ≃L[𝕜] F') (x : M) :
    (Phi.transContinuousLinearEquiv e f) x = Phi x := rfl
@[simp] theorem transContinuousLinearEquiv_symm (Phi : PartialDiffeomorph I J M N n)
    (e : E ≃L[𝕜] E') (f : F ≃L[𝕜] F') :
    (Phi.transContinuousLinearEquiv e f).symm = Phi.symm.transContinuousLinearEquiv f e := rfl
variable {G G' : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup G'] [NormedSpace 𝕜 G']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 G H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

theorem transContinuousLinearEquiv_trans
    (Phi : PartialDiffeomorph I J M N n) (Psi : PartialDiffeomorph J K N P n)
    (e : E ≃L[𝕜] E') (f : F ≃L[𝕜] F') (g : G ≃L[𝕜] G') :
    (Phi.trans Psi).transContinuousLinearEquiv e g =
      (Phi.transContinuousLinearEquiv e f).trans (Psi.transContinuousLinearEquiv f g) := rfl

def ofTransContinuousLinearEquiv (e : E ≃L[𝕜] E') (f : F ≃L[𝕜] F')
    (Phi : PartialDiffeomorph (I.transContinuousLinearEquiv e) (J.transContinuousLinearEquiv f) M N n) :
    PartialDiffeomorph I J M N n where
  toPartialEquiv := Phi.toPartialEquiv
  open_source := Phi.open_source
  open_target := Phi.open_target
  contMDiffOn_toFun := by simpa only [ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_left,
    ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_right] using Phi.contMDiffOn_toFun
  contMDiffOn_invFun := by simpa only [ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_left,
    ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_right] using Phi.contMDiffOn_invFun
@[simp] theorem transContinuousLinearEquiv_ofTransContinuousLinearEquiv
    (e : E ≃L[𝕜] E') (f : F ≃L[𝕜] F')
    (Phi : PartialDiffeomorph (I.transContinuousLinearEquiv e) (J.transContinuousLinearEquiv f) M N n) :
    (Phi.ofTransContinuousLinearEquiv e f).transContinuousLinearEquiv e f = Phi := rfl
@[simp] theorem ofTransContinuousLinearEquiv_transContinuousLinearEquiv
    (Phi : PartialDiffeomorph I J M N n) (e : E ≃L[𝕜] E') (f : F ≃L[𝕜] F') :
    (Phi.transContinuousLinearEquiv e f).ofTransContinuousLinearEquiv e f = Phi := rfl

end PartialDiffeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/ModelChange.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/ModelChangeRoundtrip.lean ======
section


open scoped ContDiff

namespace ContinuousLinearEquiv

variable {𝕜 E F H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}

theorem isManifold_transContinuousLinearEquiv_iff (e : E ≃L[𝕜] F) :
    IsManifold (I.transContinuousLinearEquiv e) n M ↔ IsManifold I n M := by
  constructor
  · intro h
    let _ := h
    have hback : IsManifold
        ((I.transContinuousLinearEquiv e).transContinuousLinearEquiv e.symm) n M :=
      inferInstance
    simpa only [ModelWithCorners.transContinuousLinearEquiv_symm] using hback
  · intro h
    let _ := h
    infer_instance

end ContinuousLinearEquiv
end
-- ====== end DifferentialGeometry/Topology/Manifold/ModelChangeRoundtrip.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/ModelChange.lean ======
section



noncomputable section

universe u uE uF uH

namespace DifferentialGeometry.CheegerGromovCompactness

open scoped _root_.Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2

def PointedRiemannianManifold.transContinuousLinearEquiv
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I)) (e : E ≃L[ℝ] F) :
    PointedRiemannianManifold.{u, uF, uH} (I := I.transContinuousLinearEquiv e) where
  M := P.M
  topology := P.topology
  charted := P.charted
  smooth := inferInstance
  sigmaCompact := P.sigmaCompact
  t2 := P.t2
  t2TangentBundle := inferInstance
  basepoint := P.basepoint
  metric := P.metric.transContinuousLinearEquiv e

@[simp]
theorem PointedRiemannianManifold.transContinuousLinearEquiv_carrier
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I)) (e : E ≃L[ℝ] F) :
    (P.transContinuousLinearEquiv e).M = P.M := rfl

@[simp]
theorem PointedRiemannianManifold.transContinuousLinearEquiv_basepoint
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I)) (e : E ≃L[ℝ] F) :
    (P.transContinuousLinearEquiv e).basepoint = P.basepoint := rfl

@[simp]
theorem PointedRiemannianManifold.transContinuousLinearEquiv_metric
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I)) (e : E ≃L[ℝ] F) :
    (P.transContinuousLinearEquiv e).metric = P.metric.transContinuousLinearEquiv e := rfl

def PointedRiemannianSeq.transContinuousLinearEquiv
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I)) (e : E ≃L[ℝ] F) :
    PointedRiemannianSeq.{u, uF, uH} (I := I.transContinuousLinearEquiv e) where
  obj k := (X.obj k).transContinuousLinearEquiv e

@[simp]
theorem PointedRiemannianSeq.transContinuousLinearEquiv_obj
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I)) (e : E ≃L[ℝ] F) (k : ℕ) :
    (X.transContinuousLinearEquiv e).obj k = (X.obj k).transContinuousLinearEquiv e := rfl

def PointedRiemannianConvergenceMaps.transContinuousLinearEquiv
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps X P subseq) (e : E ≃L[ℝ] F) :
    PointedRiemannianConvergenceMaps (X.transContinuousLinearEquiv e)
      (P.transContinuousLinearEquiv e) subseq where
  partialDiffeomorph k :=
    { toPartialEquiv := (Phi.partialDiffeomorph k).toPartialEquiv
      open_source := (Phi.partialDiffeomorph k).open_source
      open_target := (Phi.partialDiffeomorph k).open_target
      contMDiffOn_toFun :=
        (e.contMDiffOn_transContinuousLinearEquiv_left).mpr
          ((e.contMDiffOn_transContinuousLinearEquiv_right).mpr
            (Phi.partialDiffeomorph k).contMDiffOn_toFun)
      contMDiffOn_invFun :=
        (e.contMDiffOn_transContinuousLinearEquiv_left).mpr
          ((e.contMDiffOn_transContinuousLinearEquiv_right).mpr
            (Phi.partialDiffeomorph k).contMDiffOn_invFun) }
  source_exhausts := Phi.source_exhausts
  base_mem := Phi.base_mem
  basepoint_map := Phi.basepoint_map

@[simp]
theorem PointedRiemannianConvergenceMaps.transContinuousLinearEquiv_partialEquiv
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps X P subseq) (e : E ≃L[ℝ] F) (k : ℕ) :
    ((Phi.transContinuousLinearEquiv e).partialDiffeomorph k).toPartialEquiv =
      (Phi.partialDiffeomorph k).toPartialEquiv := rfl

@[simp]
theorem PointedRiemannianConvergenceMaps.transContinuousLinearEquiv_source
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps X P subseq) (e : E ≃L[ℝ] F) (k : ℕ) :
    (Phi.transContinuousLinearEquiv e).source k = Phi.source k := rfl

@[simp]
theorem PointedRiemannianConvergenceMaps.transContinuousLinearEquiv_target
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps X P subseq) (e : E ≃L[ℝ] F) (k : ℕ) :
    (Phi.transContinuousLinearEquiv e).target k = Phi.target k := rfl

@[simp]
theorem PointedRiemannianConvergenceMaps.transContinuousLinearEquiv_map
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps X P subseq) (e : E ≃L[ℝ] F) (k : ℕ) :
    (Phi.transContinuousLinearEquiv e).map k = Phi.map k := rfl

@[simp]
theorem PointedRiemannianConvergenceMaps.transContinuousLinearEquiv_symm
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps X P subseq) (e : E ≃L[ℝ] F) (k : ℕ) :
    (((Phi.transContinuousLinearEquiv e).partialDiffeomorph k).symm :
      (X.obj (subseq k)).M → P.M) = (Phi.partialDiffeomorph k).symm := rfl

section InverseManifold

variable [FiniteDimensional ℝ E]

def PointedRiemannianManifold.ofTransContinuousLinearEquiv
    (e : E ≃L[ℝ] F) (P : PointedRiemannianManifold.{u, uF, uH} (I.transContinuousLinearEquiv e)) :
    PointedRiemannianManifold.{u, uE, uH} I := by
  let _ : IsManifold I ∞ P.M :=
    (ContinuousLinearEquiv.isManifold_transContinuousLinearEquiv_iff (I := I) (M := P.M) (n := ∞) e).mp P.smooth
  exact {
    M := P.M
    topology := P.topology
    charted := P.charted
    smooth := inferInstance
    t2 := P.t2
    sigmaCompact := P.sigmaCompact
    t2TangentBundle := inferInstance
    basepoint := P.basepoint
    metric := Diffeomorph.pullbackMetricCross P.metric
      (ContinuousLinearEquiv.toTransContinuousLinearEquiv I P.M e) }

theorem PointedRiemannianManifold.transContinuousLinearEquiv_ofTransContinuousLinearEquiv
    (e : E ≃L[ℝ] F) (P : PointedRiemannianManifold.{u, uF, uH} (I.transContinuousLinearEquiv e)) :
    (P.ofTransContinuousLinearEquiv e).transContinuousLinearEquiv e = P := by
  rcases P with @⟨M, topology, charted, smooth, sigmaCompact, t2, t2Tangent, base, g⟩
  let _ := topology
  let _ := charted
  let _ := smooth
  let _ := sigmaCompact
  let _ := t2
  let _ : IsManifold I ∞ M :=
    (ContinuousLinearEquiv.isManifold_transContinuousLinearEquiv_iff (I := I) (M := M) (n := ∞) e).mp smooth
  have hg : (Diffeomorph.pullbackMetricCross g
      (ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e)).transContinuousLinearEquiv e = g := by
    rw [SmoothRiemannianMetric.transContinuousLinearEquiv, Diffeomorph.pullbackMetricCross_trans]
    have heq : (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e).symm.trans
        (ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e) =
          _root_.Diffeomorph.refl (I.transContinuousLinearEquiv e) M ∞ := by ext x; rfl
    rw [heq, Diffeomorph.pullbackMetricCross_refl]
  dsimp only [PointedRiemannianManifold.ofTransContinuousLinearEquiv,
    PointedRiemannianManifold.transContinuousLinearEquiv]
  congr 1


theorem PointedRiemannianManifold.ofTransContinuousLinearEquiv_transContinuousLinearEquiv
    (P : PointedRiemannianManifold.{u, uE, uH} I) (e : E ≃L[ℝ] F) :
    (P.transContinuousLinearEquiv e).ofTransContinuousLinearEquiv e = P := by
  rcases P with @⟨M, topology, charted, smooth, sigmaCompact, t2, t2Tangent, base, g⟩
  let _ := topology
  let _ := charted
  let _ := smooth
  let _ := sigmaCompact
  let _ := t2
  have hg := g.pullback_transContinuousLinearEquiv e
  dsimp only [PointedRiemannianManifold.ofTransContinuousLinearEquiv,
    PointedRiemannianManifold.transContinuousLinearEquiv]
  congr 1

theorem PointedRiemannianManifold.transContinuousLinearEquiv_surjective
    (e : E ≃L[ℝ] F) :
    Function.Surjective (fun P : PointedRiemannianManifold.{u, uE, uH} I =>
      P.transContinuousLinearEquiv e) :=
  fun P => ⟨P.ofTransContinuousLinearEquiv e, P.transContinuousLinearEquiv_ofTransContinuousLinearEquiv e⟩


end InverseManifold

section InverseMaps

variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{u, uE, uH} I} {phi : ℕ → ℕ}

def PointedRiemannianConvergenceMaps.ofTransContinuousLinearEquiv (e : E ≃L[ℝ] F)
    (Phi : PointedRiemannianConvergenceMaps (X.transContinuousLinearEquiv e)
      (P.transContinuousLinearEquiv e) phi) : PointedRiemannianConvergenceMaps X P phi where
  partialDiffeomorph k := (Phi.partialDiffeomorph k).ofTransContinuousLinearEquiv e e
  source_exhausts := Phi.source_exhausts
  base_mem := Phi.base_mem
  basepoint_map := Phi.basepoint_map

@[simp] theorem PointedRiemannianConvergenceMaps.transContinuousLinearEquiv_ofTransContinuousLinearEquiv
    (e : E ≃L[ℝ] F)
    (Phi : PointedRiemannianConvergenceMaps (X.transContinuousLinearEquiv e)
      (P.transContinuousLinearEquiv e) phi) :
    (Phi.ofTransContinuousLinearEquiv e).transContinuousLinearEquiv e = Phi := rfl

@[simp] theorem PointedRiemannianConvergenceMaps.ofTransContinuousLinearEquiv_transContinuousLinearEquiv
    (Phi : PointedRiemannianConvergenceMaps X P phi) (e : E ≃L[ℝ] F) :
    (Phi.transContinuousLinearEquiv e).ofTransContinuousLinearEquiv e = Phi := rfl


end InverseMaps

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/ModelChange.lean ======
