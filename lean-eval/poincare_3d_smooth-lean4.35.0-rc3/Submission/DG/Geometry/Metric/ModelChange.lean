-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/MFDeriv/ModelTransport.lean, DifferentialGeometry/Geometry/Metric/ModelChange.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.Diffeomorph
import Submission.DG.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import Submission.DG.Geometry.Metric.Pullback.Cross
import Submission.DG.Topology.Manifold.ModelWithCorners

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/MFDeriv/ModelTransport.lean ======
section

open Set Function
open scoped Manifold ContDiff
namespace DifferentialGeometry.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

private theorem writtenInExtChartAt_id_transContinuousLinearEquiv_apply
    (e : E ≃L[𝕜] F) (x : N) (y : F) :
    writtenInExtChartAt (I.transContinuousLinearEquiv e) I x (id : N → N) y =
      (extChartAt I x) ((extChartAt I x).symm (e.symm y)) := by
  simp only [writtenInExtChartAt, Function.comp_apply, id_eq,
    ModelWithCorners.coe_extChartAt_transContinuousLinearEquiv_symm]

private theorem writtenInExtChartAt_id_transContinuousLinearEquiv_eqOn
    (e : E ≃L[𝕜] F) (x : N) :
    Set.EqOn (writtenInExtChartAt (I.transContinuousLinearEquiv e) I x (id : N → N))
      (fun y : F => e.symm y) (extChartAt (I.transContinuousLinearEquiv e) x).target := by
  intro y hy
  rw [writtenInExtChartAt_id_transContinuousLinearEquiv_apply]
  have hy' : e.symm y ∈ (extChartAt I x).target := by
    rwa [ModelWithCorners.extChartAt_transContinuousLinearEquiv_target] at hy
  exact (extChartAt I x).right_inv hy'

private theorem hasFDerivWithinAt_writtenInExtChartAt_id_transContinuousLinearEquiv
    (e : E ≃L[𝕜] F) (x : N) :
    HasFDerivWithinAt
      (writtenInExtChartAt (I.transContinuousLinearEquiv e) I x (id : N → N))
      e.symm.toContinuousLinearMap (range (I.transContinuousLinearEquiv e))
      ((extChartAt (I.transContinuousLinearEquiv e) x) x) := by
  have hbase : HasFDerivWithinAt (fun y : F => e.symm y) e.symm.toContinuousLinearMap
      (range (I.transContinuousLinearEquiv e))
      ((extChartAt (I.transContinuousLinearEquiv e) x) x) :=
    e.symm.hasFDerivWithinAt
  have hpoint : (writtenInExtChartAt (I.transContinuousLinearEquiv e) I x (id : N → N))
      ((extChartAt (I.transContinuousLinearEquiv e) x) x) =
      e.symm ((extChartAt (I.transContinuousLinearEquiv e) x) x) :=
    writtenInExtChartAt_id_transContinuousLinearEquiv_eqOn (I := I) e x (mem_extChartAt_target x)
  refine hbase.congr_of_eventuallyEq ?_ hpoint
  rw [Filter.EventuallyEq,
    ← nhdsWithin_extChartAt_target_eq (I := I.transContinuousLinearEquiv e) x]
  exact eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun _ hy =>
    writtenInExtChartAt_id_transContinuousLinearEquiv_eqOn (I := I) e x hy)

theorem mfderiv_id_transContinuousLinearEquiv (e : E ≃L[𝕜] F) (x : N) :
    mfderiv (I.transContinuousLinearEquiv e) I (id : N → N) x = e.symm.toContinuousLinearMap :=
  HasMFDerivAt.mfderiv (f := (id : N → N))
    ⟨continuousAt_id,
      hasFDerivWithinAt_writtenInExtChartAt_id_transContinuousLinearEquiv (I := I) e x⟩


variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 G H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

theorem mfderiv_transContinuousLinearEquiv (I : ModelWithCorners 𝕜 E H)
    (e : E ≃L[𝕜] F)
    {f : N → M} {x : N} (hf : MDifferentiableAt I J f x) :
    mfderiv (I.transContinuousLinearEquiv e) J f x =
      (mfderiv I J f x).comp e.symm.toContinuousLinearMap := by
  let Phi := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I N e).symm
  have hPhi := Phi.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) x
  have h := mfderiv_comp x hf hPhi
  change mfderiv (I.transContinuousLinearEquiv e) J f x =
    (mfderiv I J f x).comp (mfderiv (I.transContinuousLinearEquiv e) I id x) at h
  rw [mfderiv_id_transContinuousLinearEquiv] at h
  exact h

variable {G' : Type*} [NormedAddCommGroup G'] [NormedSpace 𝕜 G']

theorem mfderiv_transContinuousLinearEquiv_naturality
    (e : E ≃L[𝕜] F) (f : G ≃L[𝕜] G')
    {g : N → M} {x : N} (hg : MDifferentiableAt I J g x) :
    f.symm.toContinuousLinearMap.comp
        (mfderiv (I.transContinuousLinearEquiv e) (J.transContinuousLinearEquiv f) g x) =
      (mfderiv I J g x).comp e.symm.toContinuousLinearMap := by
  let Phi := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I N e).symm
  let Psi := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) J M f
  have hPsi := Psi.symm.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) (g x)
  have hg' : MDifferentiableAt (I.transContinuousLinearEquiv e) (J.transContinuousLinearEquiv f) g x :=
    (Psi.mdifferentiable (by simp) (g x)).comp x
      (hg.comp x (Phi.mdifferentiable (by simp) x))
  have h := mfderiv_comp x hPsi hg'
  change mfderiv (I.transContinuousLinearEquiv e) J g x =
    (mfderiv (J.transContinuousLinearEquiv f) J id (g x)).comp
      (mfderiv (I.transContinuousLinearEquiv e) (J.transContinuousLinearEquiv f) g x) at h
  rw [mfderiv_id_transContinuousLinearEquiv, mfderiv_transContinuousLinearEquiv I e hg] at h
  exact h.symm

end DifferentialGeometry.Manifold
end
-- ====== end DifferentialGeometry/Topology/Manifold/MFDeriv/ModelTransport.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ModelChange.lean ======
section


namespace DifferentialGeometry.SmoothRiemannianMetric

open scoped _root_.Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def transContinuousLinearEquiv
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F) :
    SmoothRiemannianMetric (I.transContinuousLinearEquiv e) M :=
  Diffeomorph.pullbackMetricCross g (ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e).symm

omit [FiniteDimensional ℝ E] in
theorem transContinuousLinearEquiv_inner
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (x : M) (v w : TangentSpace (I.transContinuousLinearEquiv e) x) :
    (g.transContinuousLinearEquiv e).inner x v w =
      g.inner x (e.symm v) (e.symm w) := by
  have h := Diffeomorph.pullbackMetricCross_inner g
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e).symm x v w
  change _ = g.inner x (mfderiv (I.transContinuousLinearEquiv e) I id x v)
    (mfderiv (I.transContinuousLinearEquiv e) I id x w) at h
  rw [DifferentialGeometry.Manifold.mfderiv_id_transContinuousLinearEquiv] at h
  exact h

theorem pullback_transContinuousLinearEquiv
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F) :
    Diffeomorph.pullbackMetricCross (g.transContinuousLinearEquiv e)
      (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e) = g := by
  rw [transContinuousLinearEquiv, Diffeomorph.pullbackMetricCross_trans]
  have hΦ : (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e).trans
      (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e).symm =
        Diffeomorph.refl I M ∞ := by ext x; rfl
  rw [hΦ, Diffeomorph.pullbackMetricCross_refl]

theorem restrictOpen_transContinuousLinearEquiv
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F) (U : TopologicalSpace.Opens M) :
    (g.transContinuousLinearEquiv e).restrictOpen U = (g.restrictOpen U).transContinuousLinearEquiv e := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hL := g.transContinuousLinearEquiv_inner e x.val v w
  have hR := (g.restrictOpen U).transContinuousLinearEquiv_inner e x v w
  exact hL.trans hR.symm

end

end DifferentialGeometry.SmoothRiemannianMetric

namespace DifferentialGeometry

open scoped _root_.Manifold ContDiff

variable {E E' F F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

omit [FiniteDimensional ℝ F] in
theorem Diffeomorph.pullbackMetricCross_transContinuousLinearEquiv_of_coe_eq
    (g : SmoothRiemannianMetric J N) (e : E ≃L[ℝ] E') (f : F ≃L[ℝ] F')
    (Phi : M ≃ₘ⟮I, J⟯ N)
    (Psi : M ≃ₘ⟮I.transContinuousLinearEquiv e, J.transContinuousLinearEquiv f⟯ N)
    (h : (Psi : M → N) = Phi) :
    Diffeomorph.pullbackMetricCross (g.transContinuousLinearEquiv f) Psi =
      (Diffeomorph.pullbackMetricCross g Phi).transContinuousLinearEquiv e := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hL := Diffeomorph.pullbackMetricCross_inner (g.transContinuousLinearEquiv f) Psi x v w
  have hL' := g.transContinuousLinearEquiv_inner f (Psi x)
    (mfderiv (I.transContinuousLinearEquiv e) (J.transContinuousLinearEquiv f) Psi x v)
    (mfderiv (I.transContinuousLinearEquiv e) (J.transContinuousLinearEquiv f) Psi x w)
  have hR := (Diffeomorph.pullbackMetricCross g Phi).transContinuousLinearEquiv_inner e x v w
  have hR' := Diffeomorph.pullbackMetricCross_inner g Phi x (e.symm v) (e.symm w)
  apply (hL.trans hL').trans
  apply Eq.trans ?_ (hR.trans hR').symm
  rw [h]
  have hd := DifferentialGeometry.Manifold.mfderiv_transContinuousLinearEquiv_naturality e f
    (Phi.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) x)
  have hv := congrArg (fun T => T v) hd
  have hw := congrArg (fun T => T w) hd
  exact congrArg₂ (fun a b : F => g.inner (Phi x) a b) hv hw

end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Metric/ModelChange.lean ======
