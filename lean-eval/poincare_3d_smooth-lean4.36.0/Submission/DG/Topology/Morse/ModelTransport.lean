-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/MFDeriv/Interior.lean, DifferentialGeometry/Topology/Morse/InteriorRestriction.lean, DifferentialGeometry/Topology/Manifold/ContMDiff/Interior.lean, DifferentialGeometry/Topology/Morse/ModelTransport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Submission.DG.Topology.Manifold.InteriorAtlas
import Submission.DG.Topology.Morse.Defs
import Submission.DG.Topology.Manifold.InteriorChart
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Submission.DG.Topology.Morse.CriticalPoint
import Submission.DG.Topology.Morse.HessianNaturality

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/MFDeriv/Interior.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Manifold
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners 𝕜 E H)

theorem mfderiv_eq_fderiv_extChartAt_of_isInteriorPoint {f : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(𝕜, F) f x) (hx : I.IsInteriorPoint x) :
    (show E →L[𝕜] F from mfderiv I 𝓘(𝕜, F) f x) =
      fderiv 𝕜 (fun y => f ((extChartAt I x).symm y)) (extChartAt I x x) := by
  rw [hf.mfderiv, fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hx)]
  rfl

theorem extChartAt_subtype_val_symm_eventuallyEq (U : TopologicalSpace.Opens M) (x : U) :
    (extChartAt I (x : M)).symm =ᶠ[𝓝 (extChartAt I (x : M) x)]
      Subtype.val ∘ (extChartAt I x).symm := by
  have ht : Tendsto I.symm (𝓝 (extChartAt I (x : M) x))
      (𝓝 (chartAt H (x : M) x)) := by
    convert! I.continuous_symm.continuousAt.tendsto using 1
    change 𝓝 (chartAt H (x : M) x) = 𝓝 (I.symm (I (chartAt H (x : M) x)))
    rw [I.left_inv]
  exact (U.chartAt_subtype_val_symm_eventuallyEq (H := H) (x := x)).comp_tendsto ht

theorem mfderiv_openRestriction {U : TopologicalSpace.Opens M} {f : M → F}
    (hf : ContMDiff I 𝓘(𝕜, F) ∞ f) (x : U) (hx : I.IsInteriorPoint (x : M)) :
    (show E →L[𝕜] F from mfderiv I 𝓘(𝕜, F) (fun y : U => f y) x) =
      (show E →L[𝕜] F from mfderiv I 𝓘(𝕜, F) f (x : M)) := by
  erw [mfderiv_eq_fderiv_extChartAt_of_isInteriorPoint I
    ((hf.comp contMDiff_subtype_val).mdifferentiableAt (by simp))
    (I.isInteriorPoint_iff_isInteriorPoint_val.mpr hx),
    mfderiv_eq_fderiv_extChartAt_of_isInteriorPoint I (hf.mdifferentiableAt (by simp)) hx]
  change fderiv 𝕜 (fun y => f (((extChartAt I x).symm y : U) : M))
      (extChartAt I (x : M) x) = _
  exact ((extChartAt_subtype_val_symm_eventuallyEq I U x).fun_comp f).fderiv_eq.symm

theorem mfderiv_interiorAtlas [IsManifold I ∞ M] [BoundarylessManifold I M]
    {f : M → F} (hf : ContMDiff I 𝓘(𝕜, F) ∞ f) (x : M) :
    let _ := interiorChartedSpace I ∞ (M := M)
    (show E →L[𝕜] F from mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f x) =
      (show E →L[𝕜] F from mfderiv I 𝓘(𝕜, F) f x) := by
  let _ := interiorChartedSpace I ∞ (M := M)
  change (show E →L[𝕜] F from mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f x) =
    (show E →L[𝕜] F from mfderiv I 𝓘(𝕜, F) f x)
  have hf' : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, F) ∞ f :=
    hf.comp (contMDiff_interiorAtlas_id I ∞)
  erw [mfderiv_eq_fderiv_extChartAt_of_isInteriorPoint 𝓘(𝕜, E)
    (hf'.mdifferentiableAt (by simp)) BoundarylessManifold.isInteriorPoint,
    mfderiv_eq_fderiv_extChartAt_of_isInteriorPoint I
      (hf.mdifferentiableAt (by simp)) BoundarylessManifold.isInteriorPoint]
  rfl
end DifferentialGeometry.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/MFDeriv/Interior.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/InteriorRestriction.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.Morse
namespace DifferentialGeometry.Morse
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)


theorem isCriticalPointAt_openRestriction {U : TopologicalSpace.Opens M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : U) (hx : I.IsInteriorPoint (x : M)) :
    IsCriticalPointAt I (fun y : U => f y) x ↔ IsCriticalPointAt I f (x : M) := by
  change (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun y : U => f y) x) = 0 ↔
    (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) f (x : M)) = 0
  erw [DifferentialGeometry.Manifold.mfderiv_openRestriction I hf x hx]


theorem chartHessianAt_openRestriction (U : TopologicalSpace.Opens M) (f : M → ℝ) (x : U) :
    chartHessianAt (fun y => f (((extChartAt I x).symm y : U) : M)) (extChartAt I x x) =
      chartHessianAt (fun y => f ((extChartAt I (x : M)).symm y)) (extChartAt I (x : M) x) := by
  have h : fderiv ℝ (fderiv ℝ (fun y => f ((extChartAt I (x : M)).symm y)))
      (extChartAt I (x : M) x) =
      fderiv ℝ (fderiv ℝ (fun y => f (((extChartAt I x).symm y : U) : M)))
        (extChartAt I (x : M) x) :=
    ((DifferentialGeometry.Manifold.extChartAt_subtype_val_symm_eventuallyEq I U x).fun_comp f).fderiv.fderiv_eq
  ext v
  change (fderiv ℝ (fderiv ℝ (fun y => f (((extChartAt I x).symm y : U) : M)))
    (extChartAt I (x : M) x)) v v = _
  rw [← h]
  rfl


theorem isNondegenerateCriticalPointAt_openRestriction
    {U : TopologicalSpace.Opens M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : U) (hx : I.IsInteriorPoint (x : M)) :
    IsNondegenerateCriticalPointAt I (fun y : U => f y) x ↔
      IsNondegenerateCriticalPointAt I f (x : M) := by
  unfold IsNondegenerateCriticalPointAt
  rw [isCriticalPointAt_openRestriction I hf x hx, chartHessianAt_openRestriction I U f x]

variable [IsManifold I ∞ M] [BoundarylessManifold I M]


theorem isCriticalPointAt_interiorAtlas {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    let _ := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := M)
    IsCriticalPointAt 𝓘(ℝ, E) f x ↔ IsCriticalPointAt I f x := by
  let _ := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := M)
  change (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) = 0 ↔
    (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) f x) = 0
  erw [DifferentialGeometry.Manifold.mfderiv_interiorAtlas I hf x]


theorem chartHessianAt_interiorAtlas (f : M → ℝ) (x : M) :
    let _ := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := M)
    chartHessianAt (fun y => f ((extChartAt 𝓘(ℝ, E) x).symm y))
      (extChartAt 𝓘(ℝ, E) x x) =
      chartHessianAt (fun y => f ((extChartAt I x).symm y)) (extChartAt I x x) := rfl


theorem isNondegenerateCriticalPointAt_interiorAtlas {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    let _ := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := M)
    IsNondegenerateCriticalPointAt 𝓘(ℝ, E) f x ↔ IsNondegenerateCriticalPointAt I f x := by
  let _ := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := M)
  change (IsCriticalPointAt 𝓘(ℝ, E) f x ∧ _) ↔ (IsCriticalPointAt I f x ∧ _)
  have hc : IsCriticalPointAt 𝓘(ℝ, E) f x ↔ IsCriticalPointAt I f x :=
    isCriticalPointAt_interiorAtlas I hf x
  rw [hc]
  rfl
end DifferentialGeometry.Morse
end
end
-- ====== end DifferentialGeometry/Topology/Morse/InteriorRestriction.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/ContMDiff/Interior.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff
namespace DifferentialGeometry.Manifold
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners 𝕜 E H) {n : ℕ∞ω} [IsManifold I n M]

theorem contDiffAt_comp_extChartAt_symm_of_isInteriorPoint {f : M → F}
    (hf : ContMDiff I 𝓘(𝕜, F) n f) {x : M} (hx : I.IsInteriorPoint x) :
    ContDiffAt 𝕜 n (fun y => f ((extChartAt I x).symm y)) (extChartAt I x x) := by
  let c := interiorChart I n x
  have hxc : x ∈ c.source := (mem_interiorChart_source_iff I n x).mpr hx
  exact ((hf.comp_contMDiffOn c.symm.contMDiffOn).contMDiffAt
    (c.open_target.mem_nhds (c.map_source hxc))).contDiffAt

end DifferentialGeometry.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ContMDiff/Interior.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/ModelTransport.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.Morse
namespace DifferentialGeometry.Morse
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
  (e : E ≃L[ℝ] F)


theorem chartHessianAt_transContinuousLinearEquiv {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : M} (hx : I.IsInteriorPoint x)
    (hc : IsCriticalPointAt I f x) :
    chartHessianAt (fun y => f ((extChartAt (I.transContinuousLinearEquiv e) x).symm y))
      (extChartAt (I.transContinuousLinearEquiv e) x x) =
      (chartHessianAt (fun y => f ((extChartAt I x).symm y)) (extChartAt I x x)).comp
        e.symm.toLinearEquiv.toLinearMap := by
  let g : E → ℝ := fun y => f ((extChartAt I x).symm y)
  let z := extChartAt I x x
  have hg : ContDiffAt ℝ 2 g (e.symm (e z)) := by
    simpa only [e.symm_apply_apply] using
      (DifferentialGeometry.Manifold.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint I hf hx).of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have hz : fderiv ℝ g (e.symm (e z)) = 0 := by
    rw [e.symm_apply_apply]
    have hd := DifferentialGeometry.Manifold.mfderiv_eq_fderiv_extChartAt_of_isInteriorPoint
      I (hf.mdifferentiableAt (by simp)) hx
    exact hd.symm.trans hc
  have hd := fderiv_fderiv_comp_at_critical hg e.symm.contDiff.contDiffAt hz
  ext v
  change (fderiv ℝ (fderiv ℝ (g ∘ e.symm)) (e z)) v v =
    (fderiv ℝ (fderiv ℝ g) z) (e.symm v) (e.symm v)
  rw [hd, e.symm.fderiv, e.symm_apply_apply]
  rfl


theorem chartHessianAt_equivalent_transContinuousLinearEquiv {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : M} (hx : I.IsInteriorPoint x)
    (hc : IsCriticalPointAt I f x) :
    (chartHessianAt (fun y => f ((extChartAt (I.transContinuousLinearEquiv e) x).symm y))
      (extChartAt (I.transContinuousLinearEquiv e) x x)).Equivalent
      (chartHessianAt (fun y => f ((extChartAt I x).symm y)) (extChartAt I x x)) := by
  rw [chartHessianAt_transContinuousLinearEquiv I e hf hx hc]
  exact ⟨(QuadraticMap.isometryEquivOfCompLinearEquiv _ e.symm.toLinearEquiv).symm⟩


theorem sigNeg_chartHessianAt_transContinuousLinearEquiv {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : M} (hx : I.IsInteriorPoint x)
    (hc : IsCriticalPointAt I f x) :
    sigNeg (chartHessianAt (fun y => f ((extChartAt (I.transContinuousLinearEquiv e) x).symm y))
      (extChartAt (I.transContinuousLinearEquiv e) x x)) =
      sigNeg (chartHessianAt (fun y => f ((extChartAt I x).symm y)) (extChartAt I x x)) :=
  (chartHessianAt_equivalent_transContinuousLinearEquiv I e hf hx hc).sigNeg_eq


theorem isNondegenerateCriticalPointAt_transContinuousLinearEquiv_iff {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : M} (hx : I.IsInteriorPoint x) :
    IsNondegenerateCriticalPointAt (I.transContinuousLinearEquiv e) f x ↔
      IsNondegenerateCriticalPointAt I f x := by
  unfold IsNondegenerateCriticalPointAt
  rw [isCriticalPointAt_transContinuousLinearEquiv_iff I e f x]
  by_cases hc : IsCriticalPointAt I f x
  · simp only [hc, true_and]
    rw [chartHessianAt_transContinuousLinearEquiv I e hf hx hc, QuadraticMap.associated_comp]
    convert! LinearMap.separatingLeft_congr_iff
      (B := QuadraticMap.associated (R := ℝ)
        (chartHessianAt (fun y => f ((extChartAt I x).symm y)) (extChartAt I x x)))
      e.toLinearEquiv e.toLinearEquiv using 1
  · simp only [hc, false_and]
end DifferentialGeometry.Morse
end
end
-- ====== end DifferentialGeometry/Topology/Morse/ModelTransport.lean ======
