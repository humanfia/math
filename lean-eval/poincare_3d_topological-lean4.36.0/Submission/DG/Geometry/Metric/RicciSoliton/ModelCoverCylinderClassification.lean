-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Tensor/Exterior/Pullback.lean, DifferentialGeometry/Tensor/Exterior/Descent.lean, DifferentialGeometry/Tensor/Exterior/Diffeomorph.lean, DifferentialGeometry/Tensor/Alternating/Determinant.lean, DifferentialGeometry/Geometry/Metric/Cylinder/TangentFraming.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/CylinderOrientation.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/ModelCoverCylinderClassification.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiffMap
import Submission.DG.Tensor.Exterior.Exact
import Submission.DG.Bundle.TangentSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.Determinant
import Submission.DG.Bundle.Hom.Regularity
import Submission.DG.Tensor.Alternating.BundleCompSmooth
import Submission.DG.Tensor.Exterior.Defs
import Submission.DG.Geometry.Metric.Sphere.Round.ProjectedConnection
import Submission.DG.Geometry.Metric.Sphere.Isometry.OrthogonalAction
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Order.IntermediateValue
import Submission.DG.Geometry.Metric.RicciSoliton.CylinderQuotientDiffeomorph
import Submission.DG.Geometry.Metric.RicciSoliton.ModelCoverRoundThreeCylinder
import Submission.DG.Geometry.Metric.RicciSoliton.ModelCoverCylinderQuotient
import Submission.DG.Topology.Covering.QuotientDiffeomorph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Tensor/Exterior/Pullback.lean ======
section


noncomputable section


open Bundle Set ContinuousAlternatingMap Function Filter
open scoped Topology Manifold ContDiff Bundle

namespace DifferentialGeometry
namespace DifferentialForm

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {k : ℕ}
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]

private lemma pullback_localRep_eq {f : M → N} (η : DifferentialForm IN N k) {x₀ x : M}
    (hx₀ : x ∈ (extChartAt IM x₀).source) (hfx : f x ∈ (extChartAt IN (f x₀)).source) :
    (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x₀
        ⟨x, (η (f x)).compContinuousLinearMap (mfderiv IM IN f x)⟩).2 =
      ((trivializationAt (EN [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EN (TangentSpace IN) ℝ
          (Bundle.Trivial N ℝ)) (f x₀) ⟨f x, η (f x)⟩).2).compContinuousLinearMap
          (inTangentCoordinates IM IN id f
            (fun x : M => tangentLinearMapToModel (mfderiv IM IN f x)) x₀ x) := by
  rw [continuousAlternatingMap_trivializationAt_apply (m := k) (IM := IM) (M := M) (x₀ := x₀)
    (x := x)
      (L := (η (f x)).compContinuousLinearMap (mfderiv IM IN f x)),
    continuousAlternatingMap_trivializationAt_apply (m := k) (IM := IN) (M := N) (x₀ := f x₀)
      (x := f x)
      (L := η (f x))]
  rw [inTangentCoordinates_eq (I := IM) (I' := IN) (f := (id : M → M)) (g := f)
    (ϕ := fun x : M => tangentLinearMapToModel (mfderiv IM IN f x))
    (by simpa [extChartAt_source] using hx₀)
    (by simpa [extChartAt_source] using hfx)]
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (𝕜 := ℝ) (I := IN) (M := N)
    (by simpa [extChartAt_source] using hfx)]
  rw [← TangentBundle.symmL_trivializationAt_eq_core (𝕜 := ℝ) (I := IM) (M := M)
    (by simpa [extChartAt_source] using hx₀)]
  apply ContinuousAlternatingMap.ext
  intro v
  change η (f x) (fun i =>
      (mfderiv IM IN f x) ((trivializationAt EM (TangentSpace IM) x₀).symmL ℝ x (v i))) =
    η (f x) (fun i =>
      (trivializationAt EN (TangentSpace IN) (f x₀)).symmL ℝ (f x)
        ((trivializationAt EN (TangentSpace IN) (f x₀)).continuousLinearMapAt ℝ (f x)
          (tangentLinearMapToModel (mfderiv IM IN f x)
            ((trivializationAt EM (TangentSpace IM) x₀).symmL ℝ x (v i)))))
  congr 1
  funext i
  exact (Trivialization.symmL_continuousLinearMapAt (R := ℝ)
    (trivializationAt EN (TangentSpace IN) (f x₀))
    (by simpa [extChartAt_source] using hfx)
    ((mfderiv IM IN f x) ((trivializationAt EM (TangentSpace IM) x₀).symmL ℝ x (v i)))).symm

private lemma contMDiffAt_localRep (η : DifferentialForm IN N k) (y₀ : N) :
    ContMDiffAt IN 𝓘(ℝ, EN [⋀^Fin k]→L[ℝ] ℝ) ∞
      (fun y : N => (trivializationAt (EN [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EN (TangentSpace IN) ℝ
          (Bundle.Trivial N ℝ)) y₀ ⟨y, η y⟩).2) y₀ := by
  exact (Bundle.Trivialization.contMDiffAt_section_iff
    (trivializationAt (EN [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) EN (TangentSpace IN) ℝ
        (Bundle.Trivial N ℝ)) y₀)
    (mem_baseSet_trivializationAt (EN [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) EN (TangentSpace IN) ℝ
        (Bundle.Trivial N ℝ)) y₀)).mp (η.contMDiff_toFun y₀)

noncomputable def pullback (f : M → N) (hf : ContMDiff IM IN ∞ f)
    (η : DifferentialForm IN N k) : DifferentialForm IM M k :=
  ⟨fun x => (η (f x)).compContinuousLinearMap (mfderiv IM IN f x), by
    intro x₀
    let e := trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
        (Bundle.Trivial M ℝ)) x₀
    rw [Bundle.Trivialization.contMDiffAt_section_iff e
      (mem_baseSet_trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x₀)]
    have hsec : ContMDiffAt IM 𝓘(ℝ, EN [⋀^Fin k]→L[ℝ] ℝ) ∞
        (fun x : M => (trivializationAt (EN [⋀^Fin k]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin k) EN (TangentSpace IN) ℝ
            (Bundle.Trivial N ℝ)) (f x₀) ⟨f x, η (f x)⟩).2) x₀ := by
      exact (contMDiffAt_localRep η (f x₀)).comp x₀ hf.contMDiffAt
    have htc : ContMDiffAt IM 𝓘(ℝ, EM →L[ℝ] EN) ∞
        (fun x : M => inTangentCoordinates IM IN id f
          (fun x : M => tangentLinearMapToModel (mfderiv IM IN f x)) x₀ x) x₀ := by
      have hmap (x : M) : tangentLinearMapToModel (mfderiv IM IN f x) =
          (mfderiv IM IN f x : EM →L[ℝ] EN) := by
        apply ContinuousLinearMap.ext
        intro v
        rw [tangentLinearMapToModel_apply,
          tangentSpaceModelContinuousLinearEquiv_apply,
          tangentSpaceModelContinuousLinearEquiv_symm_apply]
        rfl
      simpa only [inTangentCoordinates, hmap] using!
        (ContMDiffAt.mfderiv_const (I := IM) (I' := IN) (f := f) (hf := hf.contMDiffAt)
          (m := ∞) (by simp))
    let g : M → (EN [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (EM [⋀^Fin k]→L[ℝ] ℝ) := fun x =>
      ContinuousAlternatingMap.compContinuousLinearMapCLM
        (inTangentCoordinates IM IN id f
          (fun x : M => tangentLinearMapToModel (mfderiv IM IN f x)) x₀ x)
    have hg : ContMDiffAt IM 𝓘(ℝ, (EN [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (EM [⋀^Fin k]→L[ℝ] ℝ)) ∞ g x₀ := by
      exact (ContinuousAlternatingMap.compContinuousLinearMapCLM_contMDiff_of_space_real
        (F₁ := EM) (F₁' := EN) (F₂ := ℝ) (ι := Fin k)).of_le (by simp) |>.contMDiffAt.comp x₀ htc
    have hgf : ContMDiffAt IM 𝓘(ℝ, EM [⋀^Fin k]→L[ℝ] ℝ) ∞
        (fun x : M => g x ((trivializationAt (EN [⋀^Fin k]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin k) EN (TangentSpace IN) ℝ
            (Bundle.Trivial N ℝ)) (f x₀) ⟨f x, η (f x)⟩).2)) x₀ :=
      hg.clm_apply hsec
    refine hgf.congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
        (Bundle.Trivial M ℝ)) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x₀),
      (isOpen_extChartAt_source (I := IM) x₀).mem_nhds (mem_extChartAt_source x₀),
      hf.contMDiffAt.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := IN) (f x₀)).mem_nhds (mem_extChartAt_source (f x₀)))]
      with x hx₁ hx₂ hx₃
    change (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x₀
        ⟨x, (η (f x)).compContinuousLinearMap (mfderiv IM IN f x)⟩).2 =
      g x ((trivializationAt (EN [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EN (TangentSpace IN) ℝ
          (Bundle.Trivial N ℝ)) (f x₀) ⟨f x, η (f x)⟩).2)
    rw [pullback_localRep_eq (IM := IM) (M := M) (IN := IN) (N := N) (f := f) η
      (by simpa [extChartAt_source] using hx₂) (by simpa [extChartAt_source] using hx₃)]
    simp [g, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
  ⟩

@[simp] theorem pullback_apply (f : M → N) (hf : ContMDiff IM IN ∞ f)
    (η : DifferentialForm IN N k) (x : M) :
    (pullback f hf η) x = (η (f x)).compContinuousLinearMap (mfderiv IM IN f x) :=
  rfl

noncomputable def pullbackMap (f : C^∞⟮IM, M; IN, N⟯)
    (η : DifferentialForm IN N k) : DifferentialForm IM M k :=
  pullback f.1 f.2 η

@[simp] theorem pullbackMap_apply (f : C^∞⟮IM, M; IN, N⟯)
    (η : DifferentialForm IN N k) (x : M) :
    (pullbackMap f η) x = (η (f x)).compContinuousLinearMap (mfderiv IM IN f x) :=
  rfl

private lemma fderiv_chartLocalMap_eq_inTangentCoordinates (f : M → N)
    (hf : ContMDiff IM IN ∞ f) [BoundarylessManifold IM M] [BoundarylessManifold IN N]
    {x₀ z : M} (hz : z ∈ (extChartAt IM x₀).source)
    (hfz : f z ∈ (extChartAt IN (f x₀)).source) :
    fderiv ℝ (fun y : EM => (extChartAt IN (f x₀)) (f ((extChartAt IM x₀).symm y)))
        ((extChartAt IM x₀) z) =
      inTangentCoordinates IM IN id f
        (fun x : M => tangentLinearMapToModel (mfderiv IM IN f x)) x₀ z := by
  have : IsManifold IM 1 M := IsManifold.of_le (m := 1) (n := ∞) (by norm_num)
  have : IsManifold IN 1 N := IsManifold.of_le (m := 1) (n := ∞) (by norm_num)
  let c₀ := extChartAt IM x₀
  let c₁ := extChartAt IN (f x₀)
  let c₁' := extChartAt IN (f z)
  let c_z := extChartAt IM z
  let A : EN → EN := fun y => c₁ (c₁'.symm y)
  let B : EM → EN := fun y => c₁' (f (c_z.symm y))
  let C : EM → EM := fun y => c_z (c₀.symm y)
  have h₁eval : C (c₀ z) = c_z z := by
    dsimp [C]
    rw [c₀.left_inv hz]
  have h₂eval : B (c_z z) = c₁' (f z) := by
    dsimp [B]
    rw [c_z.left_inv (mem_extChartAt_source (H := HM) z)]
  have h₃eval : A (c₁' (f z)) = c₁ (f z) := by
    dsimp [A]
    rw [c₁'.left_inv (mem_extChartAt_source (H := HN) (f z))]
  have hsrc_z : z ∈ c_z.source := mem_extChartAt_source (H := HM) z
  have hsrc_fz : f z ∈ c₁'.source := mem_extChartAt_source (H := HN) (f z)
  have hdecomp : (fun y : EM => c₁ (f (c₀.symm y))) =ᶠ[𝓝 (c₀ z)] (A ∘ B ∘ C) := by
    have h₁ : c_z.source ∈ 𝓝 z :=
      (isOpen_extChartAt_source (I := IM) z).mem_nhds hsrc_z
    have h₂ : f ⁻¹' c₁'.source ∈ 𝓝 z :=
      hf.contMDiffAt.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := IN) (f z)).mem_nhds hsrc_fz)
    have h₃ : c₀.symm ⁻¹' (c_z.source ∩ f ⁻¹' c₁'.source) ∈ 𝓝 (c₀ z) := by
      have hcont : ContinuousAt c₀.symm (c₀ z) :=
        continuousAt_extChartAt_symm' (I := IM) (M := M) (x := x₀) (x' := z) hz
      have h₄ : c_z.source ∩ f ⁻¹' c₁'.source ∈ 𝓝 (c₀.symm (c₀ z)) := by
        rw [c₀.left_inv hz]
        exact Filter.inter_mem h₁ h₂
      exact hcont.preimage_mem_nhds h₄
    refine Eventually.mono h₃ ?_
    intro y hy
    have hy₁ : c₀.symm y ∈ c_z.source := hy.1
    have hy₂ : f (c₀.symm y) ∈ c₁'.source := hy.2
    dsimp [A, B, C]
    rw [show c_z.symm (c_z (c₀.symm y)) = c₀.symm y from
      c_z.left_inv hy₁,
      show c₁'.symm (c₁' (f (c₀.symm y))) = f (c₀.symm y) from
      c₁'.left_inv hy₂]
  have hfder : fderiv ℝ (fun y : EM => c₁ (f (c₀.symm y))) (c₀ z) =
      fderiv ℝ (A ∘ B ∘ C) (c₀ z) := hdecomp.fderiv_eq
  have hC : ContDiffAt ℝ ∞ C (c₀ z) := by
    have hsrc : (c₀ z) ∈ ((c₀.symm ≫ c_z).source) := by
      rw [PartialEquiv.trans_source]
      exact ⟨c₀.map_source hz, by
        have : c₀.symm (c₀ z) = z := c₀.left_inv hz
        change c₀.symm (c₀ z) ∈ c_z.source
        rw [this]
        exact mem_extChartAt_source (H := HM) z⟩
    have hc : ContDiffWithinAt ℝ ∞ (c_z ∘ c₀.symm) (range IM) (c₀ z) := by
      exact contDiffWithinAt_ext_coord_change (I := IM) z x₀ hsrc
    have hint : (c₀ z) ∈ interior (range IM) :=
      have htarget : (c₀ z) ∈ interior ((extChartAt IM x₀).target) :=
        (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := IM) (n := 1)
          (e := (chartAt HM x₀)) (hn := by norm_num)
          (he := chart_mem_atlas (H := HM) x₀)
          (hx := by simpa [extChartAt_source] using hz)).1
          (BoundarylessManifold.isInteriorPoint (I := IM) (M := M) (x := z))
      interior_mono (by intro y hy; rw [extChartAt_target] at hy; exact hy.2) htarget
    exact hc.contDiffAt (mem_interior_iff_mem_nhds.mp hint)
  have hB : ContDiffAt ℝ ∞ B (c_z z) := by
    have hw : ContDiffWithinAt ℝ ∞ (c₁' ∘ f ∘ c_z.symm) (range IM) (c_z z) :=
      (contMDiffAt_iff.mp (hf.contMDiffAt (x := z))).2
    have hint : (c_z z) ∈ interior (range IM) :=
      have htarget : (extChartAt IM z) z ∈ interior ((extChartAt IM z).target) :=
        (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := IM) (n := 1)
          (e := (chartAt HM z)) (hn := by norm_num)
          (he := chart_mem_atlas (H := HM) z)
          (hx := by simp)).1
          (BoundarylessManifold.isInteriorPoint (I := IM) (M := M) (x := z))
      interior_mono (by intro y hy; rw [extChartAt_target] at hy; exact hy.2) htarget
    exact hw.contDiffAt (mem_interior_iff_mem_nhds.mp hint)
  have hA : ContDiffAt ℝ ∞ A (c₁' (f z)) := by
    have hsrc : (c₁' (f z)) ∈ ((c₁'.symm ≫ c₁).source) := by
      rw [PartialEquiv.trans_source]
      exact ⟨c₁'.map_source hsrc_fz, by
        have : c₁'.symm (c₁' (f z)) = f z := c₁'.left_inv hsrc_fz
        change c₁'.symm (c₁' (f z)) ∈ c₁.source
        rw [this]
        simpa [c₁, extChartAt_source] using hfz⟩
    have hc : ContDiffWithinAt ℝ ∞ (c₁ ∘ c₁'.symm) (range IN) (c₁' (f z)) := by
      exact contDiffWithinAt_ext_coord_change (I := IN) (f x₀) (f z) hsrc
    have hint : (c₁' (f z)) ∈ interior (range IN) :=
      have htarget : (extChartAt IN (f z)) (f z) ∈ interior ((extChartAt IN (f z)).target) :=
        (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := IN) (n := 1)
          (e := (chartAt HN (f z))) (hn := by norm_num)
          (he := chart_mem_atlas (H := HN) (f z))
          (hx := by simp)).1
          (BoundarylessManifold.isInteriorPoint (I := IN) (M := N) (x := f z))
      interior_mono (by intro y hy; rw [extChartAt_target] at hy; exact hy.2) htarget
    exact hc.contDiffAt (mem_interior_iff_mem_nhds.mp hint)
  have hchain : fderiv ℝ (A ∘ B ∘ C) (c₀ z) =
      fderiv ℝ A (B (C (c₀ z))) ∘L fderiv ℝ B (C (c₀ z)) ∘L fderiv ℝ C (c₀ z) := by
    have h₁ : DifferentiableAt ℝ C (c₀ z) := hC.differentiableAt (by norm_num)
    have h₂ : DifferentiableAt ℝ B (C (c₀ z)) := by
      rw [h₁eval]
      exact hB.differentiableAt (by norm_num)
    have h₃ : DifferentiableAt ℝ A (B (C (c₀ z))) := by
      rw [h₁eval, h₂eval]
      exact hA.differentiableAt (by norm_num)
    have hBC : DifferentiableAt ℝ (B ∘ C) (c₀ z) :=
      DifferentiableAt.comp (g := B) (f := C) (x := c₀ z) h₂ h₁
    calc
      fderiv ℝ (A ∘ B ∘ C) (c₀ z)
          = fderiv ℝ A (B (C (c₀ z))) ∘L fderiv ℝ (B ∘ C) (c₀ z) := by
        simpa using (fderiv_comp (g := A) (f := B ∘ C) (x := c₀ z) h₃ hBC)
      _ = fderiv ℝ A (B (C (c₀ z))) ∘L
          (fderiv ℝ B (C (c₀ z)) ∘L fderiv ℝ C (c₀ z)) := by
        congr 1
        exact fderiv_comp (g := B) (f := C) (x := c₀ z) h₂ h₁
  rw [hfder, hchain, h₁eval, h₂eval]
  have hfC : fderiv ℝ C (c₀ z) = tangentCoordChange IM x₀ z z := by
    exact fderiv_chartChange_rev_eq_tangentCoordChange (IM := IM) (M := M) hz
      (BoundarylessManifold.isInteriorPoint (I := IM) (M := M) (x := z))
  have hfB : fderiv ℝ B (c_z z) =
      tangentLinearMapToModel (mfderiv IM IN f z) := by
    have hmd : MDifferentiableAt IM IN f z :=
      ContMDiff.mdifferentiableAt (I := IM) (I' := IN) hf (by norm_num)
    have hmodel : tangentLinearMapToModel (mfderiv IM IN f z) =
        fderivWithin ℝ (writtenInExtChartAt IM IN z f) (range IM) ((extChartAt IM z) z) := by
      apply ContinuousLinearMap.ext
      intro v
      rw [tangentLinearMapToModel_apply,
        tangentSpaceModelContinuousLinearEquiv_apply,
        tangentSpaceModelContinuousLinearEquiv_symm_apply]
      rw [hmd.mfderiv]
      rfl
    have hw : writtenInExtChartAt IM IN z f = fun y : EM => c₁' (f (c_z.symm y)) := by
      rfl
    have hmem : (c_z z) ∈ interior (c_z.target) :=
      (ModelWithCorners.isInteriorPoint_iff (I := IM)).mp
        (BoundarylessManifold.isInteriorPoint (I := IM) (M := M) (x := z))
    rw [hmodel, hw, fderivWithin_of_mem_nhds
      (mem_interior_iff_mem_nhds.mp
        (interior_mono (extChartAt_target_subset_range (I := IM) z) hmem))]
  have hfA : fderiv ℝ A (c₁' (f z)) = tangentCoordChange IN (f z) (f x₀) (f z) := by
    exact fderiv_chartChange_eq_tangentCoordChange (IM := IN) (M := N) hfz
      (BoundarylessManifold.isInteriorPoint (I := IN) (M := N) (x := f z))
  rw [hfC, hfB, hfA]
  rw [inTangentCoordinates_eq (I := IM) (I' := IN) (f := (id : M → M)) (g := f)
    (ϕ := fun x : M => tangentLinearMapToModel (mfderiv IM IN f x))
    (by simpa [extChartAt_source] using hz) (by simpa [extChartAt_source] using hfz)]
  simp only [id_eq, tangentBundleCore_coordChange]
  rfl

private lemma pullback_localRep_fderiv (η : DifferentialForm IN N k) (f : M → N)
    (hf : ContMDiff IM IN ∞ f) [BoundarylessManifold IM M] [BoundarylessManifold IN N]
    {x₀ z : M} (hz : z ∈ (extChartAt IM x₀).source)
    (hfz : f z ∈ (extChartAt IN (f x₀)).source) :
    (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x₀
        ⟨z, (η (f z)).compContinuousLinearMap (mfderiv IM IN f z)⟩).2 =
      ((trivializationAt (EN [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EN (TangentSpace IN) ℝ
          (Bundle.Trivial N ℝ)) (f x₀) ⟨f z, η (f z)⟩).2).compContinuousLinearMap
          (fderiv ℝ (fun y : EM => (extChartAt IN (f x₀)) (f ((extChartAt IM x₀).symm y)))
            ((extChartAt IM x₀) z)) := by
  rw [pullback_localRep_eq (IM := IM) (M := M) (IN := IN) (N := N) (f := f) η hz hfz]
  rw [← fderiv_chartLocalMap_eq_inTangentCoordinates (IM := IM) (M := M) (IN := IN) (N := N)
    f hf hz hfz]

private lemma triv_samePoint_fiber_eq_id (m : ℕ) (x : M)
    (L : Bundle.continuousAlternatingMap ℝ (Fin m) EM (TangentSpace IM) ℝ
      (Bundle.Trivial M ℝ) x) :
    (trivializationAt (EM [⋀^Fin m]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin m) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x ⟨x, L⟩).2 = L := by
  rw [continuousAlternatingMap_trivializationAt_apply (m := m) (IM := IM) (M := M) (x₀ := x)
    (x := x) (L := L)]
  have hid : (trivializationAt EM (TangentSpace IM) x).symmL ℝ x =
      ContinuousLinearMap.id ℝ EM := by
    apply ContinuousLinearMap.ext
    intro v
    rw [TangentBundle.symmL_trivializationAt_eq_core (𝕜 := ℝ) (I := IM) (M := M)
      (by simp)]
    exact tangentCoordChange_self (I := IM) (x := x) (z := x)
      (by simp)
  rw [hid]
  ext v
  rfl

theorem exteriorDerivative_pullback [BoundarylessManifold IM M] [BoundarylessManifold IN N]
    (f : M → N) (hf : ContMDiff IM IN ∞ f) (η : DifferentialForm IN N k) :
    pullback f hf (exteriorDerivative (IM := IN) (M := N) η) =
      exteriorDerivative (pullback f hf η) := by
  apply ContMDiffSection.ext
  intro x
  let c₀ := extChartAt IM x
  let c₁ := extChartAt IN (f x)
  let e := trivializationAt (EM [⋀^Fin (k + 1)]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin (k + 1)) EM (TangentSpace IM) ℝ
        (Bundle.Trivial M ℝ)) x
  let eN := trivializationAt (EN [⋀^Fin (k + 1)]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin (k + 1)) EN (TangentSpace IN) ℝ
        (Bundle.Trivial N ℝ)) (f x)
  let rep_η : EN → EN [⋀^Fin k]→L[ℝ] ℝ := fun y =>
    (trivializationAt (EN [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) EN (TangentSpace IN) ℝ
        (Bundle.Trivial N ℝ)) (f x) ⟨(extChartAt IN (f x)).symm y,
          η ((extChartAt IN (f x)).symm y)⟩).2
  let f_local : EM → EN := fun y => (extChartAt IN (f x)) (f ((extChartAt IM x).symm y))
  let rep_pb : EM → EM [⋀^Fin k]→L[ℝ] ℝ := fun y =>
    (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
        (Bundle.Trivial M ℝ)) x ⟨(extChartAt IM x).symm y,
          (pullback f hf η) ((extChartAt IM x).symm y)⟩).2
  have hx₀ : x ∈ (extChartAt IM x).source := mem_extChartAt_source (H := HM) x
  have hfx : f x ∈ (extChartAt IN (f x)).source := mem_extChartAt_source (H := HN) (f x)
  have hLHS : (e ⟨x, (pullback f hf (exteriorDerivative (IM := IN) (M := N) η)) x⟩).2 =
      ((eN ⟨f x, (exteriorDerivative (IM := IN) (M := N) η) (f x)⟩).2).compContinuousLinearMap
        (fderiv ℝ f_local (c₀ x)) := by
    simp only [pullback_apply]
    exact pullback_localRep_fderiv (η := exteriorDerivative (IM := IN) (M := N) η) (f := f)
      (hf := hf) (x₀ := x) (z := x) (by simp) (by simp)
  have hRHS : (e ⟨x, (exteriorDerivative (pullback f hf η)) x⟩).2 =
      extDeriv rep_pb (c₀ x) := by
    rw [exteriorDerivative_apply]
    exact exteriorDerivative_localRepresentation (IM := IM) (M := M) (α := pullback f hf η)
      (x₀ := x) (x := x) (by simp)
      (BoundarylessManifold.isInteriorPoint (I := IM) (M := M) (x := x))
  have hsrc_pb : ContDiffAt ℝ ∞ f_local (c₀ x) := by
    have h₁ : ContMDiffAt IM 𝓘(ℝ, EN) ∞ (fun x' : M => (extChartAt IN (f x)) (f x')) x :=
      (contMDiffAt_extChartAt' (I := IN) (M := N) (x := f x) (x' := f x)
        (by simp)).comp x hf.contMDiffAt
    have h₂ : ContMDiffAt 𝓘(ℝ, EM) IM ∞ (extChartAt IM x).symm (c₀ x) := by
      have hmem : (c₀ x) ∈ interior ((extChartAt IM x).target) :=
        (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := IM) (n := 1)
          (e := (chartAt HM x)) (hn := by norm_num)
          (he := chart_mem_atlas (H := HM) x)
          (hx := by simp)).1
          (BoundarylessManifold.isInteriorPoint (I := IM) (M := M) (x := x))
      exact (contMDiffOn_extChartAt_symm x).contMDiffAt
        (mem_interior_iff_mem_nhds.mp hmem)
    have h₃ : ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EN) ∞
        (fun y : EM => (extChartAt IN (f x)) (f ((extChartAt IM x).symm y))) (c₀ x) :=
      h₁.comp_of_eq h₂ ((extChartAt IM x).left_inv hx₀)
    change ContDiffAt ℝ ∞
      (fun y : EM => (extChartAt IN (f x)) (f ((extChartAt IM x).symm y))) (c₀ x)
    exact h₃.contDiffAt
  have hrep_η : ContDiffAt ℝ ∞ rep_η (c₁ (f x)) := by
    have h₁ : ContMDiffAt IN 𝓘(ℝ, EN [⋀^Fin k]→L[ℝ] ℝ) ∞
        (fun y : N => (trivializationAt (EN [⋀^Fin k]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin k) EN (TangentSpace IN) ℝ
            (Bundle.Trivial N ℝ)) (f x) ⟨y, η y⟩).2) (f x) :=
      contMDiffAt_localRep η (f x)
    have h₃ : ContMDiffAt 𝓘(ℝ, EN) 𝓘(ℝ, EN [⋀^Fin k]→L[ℝ] ℝ) ∞
        (fun y : EN => (trivializationAt (EN [⋀^Fin k]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin k) EN (TangentSpace IN) ℝ
            (Bundle.Trivial N ℝ)) (f x) ⟨(extChartAt IN (f x)).symm y,
              η ((extChartAt IN (f x)).symm y)⟩).2)
        (c₁ (f x)) :=
      h₁.comp_of_eq
        (by
          have hmem : (c₁ (f x)) ∈ interior ((extChartAt IN (f x)).target) :=
            (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := IN) (n := 1)
              (e := (chartAt HN (f x))) (hn := by norm_num)
              (he := chart_mem_atlas (H := HN) (f x))
              (hx := by simp)).1
              (BoundarylessManifold.isInteriorPoint (I := IN) (M := N) (x := f x))
          exact (contMDiffOn_extChartAt_symm (f x)).contMDiffAt
            (mem_interior_iff_mem_nhds.mp hmem))
        ((extChartAt IN (f x)).left_inv hfx)
    exact h₃.contDiffAt
  have hpb_rep : rep_pb =ᶠ[𝓝 (c₀ x)]
      (fun y : EM => (rep_η (f_local y)).compContinuousLinearMap (fderiv ℝ f_local y)) := by
    have hN : c₀.target ∩ c₀.symm ⁻¹' (f ⁻¹' (extChartAt IN (f x)).source) ∈
        𝓝 (c₀ x) := by
      have h₁ : c₀.target ∈ 𝓝 (c₀ x) :=
        by
          have hmem : (c₀ x) ∈ interior (c₀.target) :=
            (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := IM) (n := 1)
              (e := (chartAt HM x)) (hn := by norm_num)
              (he := chart_mem_atlas (H := HM) x)
              (hx := by simp)).1
              (BoundarylessManifold.isInteriorPoint (I := IM) (M := M) (x := x))
          exact mem_interior_iff_mem_nhds.mp hmem
      have h₂ : c₀.symm ⁻¹' (f ⁻¹' (extChartAt IN (f x)).source) ∈ 𝓝 (c₀ x) := by
        have hpre : f ⁻¹' (extChartAt IN (f x)).source ∈ 𝓝 x :=
          hf.contMDiffAt.continuousAt.preimage_mem_nhds
            ((isOpen_extChartAt_source (I := IN) (f x)).mem_nhds hfx)
        have hcont : ContinuousAt c₀.symm (c₀ x) :=
          continuousAt_extChartAt_symm' (I := IM) (M := M) (x := x) (x' := x) hx₀
        have h₃ : f ⁻¹' (extChartAt IN (f x)).source ∈ 𝓝 (c₀.symm (c₀ x)) := by
          rw [c₀.left_inv hx₀]
          exact hpre
        simpa [c₀.left_inv hx₀] using hcont.preimage_mem_nhds h₃
      exact Filter.inter_mem h₁ h₂
    refine Eventually.mono hN ?_
    intro y hy
    have hy₀ : y ∈ c₀.target := hy.1
    have hy₂ : f (c₀.symm y) ∈ (extChartAt IN (f x)).source := hy.2
    have hy₁ : c₀.symm y ∈ c₀.source := c₀.map_target hy₀
    change (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x
        ⟨(extChartAt IM x).symm y, (pullback f hf η) ((extChartAt IM x).symm y)⟩).2 =
      ((trivializationAt (EN [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EN (TangentSpace IN) ℝ
          (Bundle.Trivial N ℝ)) (f x)
        ⟨(extChartAt IN (f x)).symm ((extChartAt IN (f x)) (f ((extChartAt IM x).symm y))),
          η ((extChartAt IN (f x)).symm ((extChartAt IN (f x)) (f
            ((extChartAt IM x).symm y))))⟩).2).compContinuousLinearMap
          (fderiv ℝ (fun y : EM => (extChartAt IN (f x)) (f ((extChartAt IM x).symm y))) y)
    rw [show (pullback f hf η) ((extChartAt IM x).symm y) =
        (η (f ((extChartAt IM x).symm y))).compContinuousLinearMap
          (mfderiv IM IN f ((extChartAt IM x).symm y)) from by
      rw [pullback_apply]]
    rw [show (extChartAt IN (f x)).symm ((extChartAt IN (f x)) (f ((extChartAt IM x).symm y))) =
        f ((extChartAt IM x).symm y) from (extChartAt IN (f x)).left_inv hy₂]
    convert pullback_localRep_fderiv (η := η) (f := f) (hf := hf) (x₀ := x)
      (z := (extChartAt IM x).symm y) hy₁ hy₂ using 1
    rw [(extChartAt IM x).right_inv hy₀]
  have hExt : extDeriv rep_pb (c₀ x) =
      (extDeriv rep_η (f_local (c₀ x))).compContinuousLinearMap (fderiv ℝ f_local (c₀ x)) := by
    rw [Filter.EventuallyEq.extDeriv_eq hpb_rep]
    exact extDeriv_pullback (𝕜 := ℝ) (E := EM) (F := EN) (G := ℝ) (n := k)
      (hω := by
        have hfl : f_local (c₀ x) = c₁ (f x) := by
          change (extChartAt IN (f x)) (f ((extChartAt IM x).symm ((extChartAt IM x) x))) =
            (extChartAt IN (f x)) (f x)
          rw [(extChartAt IM x).left_inv hx₀]
        rw [hfl]
        exact hrep_η.differentiableAt (by norm_num))
      (hf := hsrc_pb) (hr := by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact ENat.LEInfty.out)
  have hdη : extDeriv rep_η (c₁ (f x)) =
      (eN ⟨f x, (exteriorDerivative (IM := IN) (M := N) η) (f x)⟩).2 := by
    rw [exteriorDerivative_apply]
    exact (exteriorDerivative_localRepresentation (IM := IN) (M := N) (α := η)
      (x₀ := f x) (x := f x) (by simp)
      (BoundarylessManifold.isInteriorPoint (I := IN) (M := N) (x := f x))).symm
  have hfinal : (e ⟨x, (pullback f hf (exteriorDerivative (IM := IN) (M := N) η)) x⟩).2 =
      (e ⟨x, (exteriorDerivative (pullback f hf η)) x⟩).2 := by
    rw [hLHS, hRHS, hExt]
    have hfl : f_local (c₀ x) = c₁ (f x) := by
      change (extChartAt IN (f x)) (f ((extChartAt IM x).symm ((extChartAt IM x) x))) =
        (extChartAt IN (f x)) (f x)
      rw [(extChartAt IM x).left_inv hx₀]
    rw [hfl]
    rw [hdη]
  have h₁ : (e ⟨x, (pullback f hf (exteriorDerivative (IM := IN) (M := N) η)) x⟩).2 =
      (pullback f hf (exteriorDerivative (IM := IN) (M := N) η)) x := by
    exact triv_samePoint_fiber_eq_id (m := k + 1) (IM := IM) (M := M) x
      ((pullback f hf (exteriorDerivative (IM := IN) (M := N) η)) x)
  have h₂ : (e ⟨x, (exteriorDerivative (pullback f hf η)) x⟩).2 =
      (exteriorDerivative (pullback f hf η)) x := by
    exact triv_samePoint_fiber_eq_id (m := k + 1) (IM := IM) (M := M) x
      ((exteriorDerivative (pullback f hf η)) x)
  rw [← h₁, ← h₂]
  exact hfinal

theorem exteriorDerivative_pullbackMap [BoundarylessManifold IM M] [BoundarylessManifold IN N]
    (f : C^∞⟮IM, M; IN, N⟯) (η : DifferentialForm IN N k) :
    pullbackMap f (exteriorDerivative (IM := IN) (M := N) η) =
      exteriorDerivative (pullbackMap f η) := by
  simpa [pullbackMap] using exteriorDerivative_pullback f.1 f.2 η

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  {l : ℕ}

theorem pullback_id (α : DifferentialForm IM M k) :
    pullback (id : M → M) (contMDiff_id (I := IM) (M := M)) α = α := by
  apply ContMDiffSection.ext
  intro x
  rw [pullback_apply]
  change (α x).compContinuousLinearMap (mfderiv IM IM (id : M → M) x) = α x
  rw [mfderiv_id]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem pullback_comp (f : M → N) (hf : ContMDiff IM IN ∞ f) (g : N → P)
    (hg : ContMDiff IN IP ∞ g) (η : DifferentialForm IP P k) :
    pullback (g ∘ f) (hg.comp hf) η = pullback f hf (pullback g hg η) := by
  apply ContMDiffSection.ext
  intro x
  rw [pullback_apply, pullback_apply, pullback_apply]
  change (η (g (f x))).compContinuousLinearMap (mfderiv IM IP (g ∘ f) x) =
    ((η (g (f x))).compContinuousLinearMap (mfderiv IN IP g (f x))).compContinuousLinearMap
      (mfderiv IM IN f x)
  rw [show mfderiv IM IP (g ∘ f) x =
      (mfderiv IN IP g (f x)).comp (mfderiv IM IN f x) from
    mfderiv_comp (g := g) (f := f) (x := x)
      (hg := hg.mdifferentiableAt (by norm_num)) (hf := hf.mdifferentiableAt (by norm_num))]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem pullback_wedge (f : M → N) (hf : ContMDiff IM IN ∞ f)
    (α : DifferentialForm IN N k) (β : DifferentialForm IN N l) :
    pullback f hf (DifferentialForm.wedge α β) =
      DifferentialForm.wedge (pullback f hf α) (pullback f hf β) := by
  apply ContMDiffSection.ext
  intro x
  change ((α (f x)) ∧[ℝ] (β (f x))).compContinuousLinearMap (mfderiv IM IN f x) =
    ((α (f x)).compContinuousLinearMap (mfderiv IM IN f x)) ∧[ℝ]
      ((β (f x)).compContinuousLinearMap (mfderiv IM IN f x))
  exact (wedge_product_compContinuousLinearMap
    (E := TangentSpace IN (f x)) (E' := TangentSpace IM x)
    (g := α (f x)) (h := β (f x)) (A := mfderiv IM IN f x))

theorem pullback_add (f : M → N) (hf : ContMDiff IM IN ∞ f)
    (α β : DifferentialForm IN N k) :
    pullback f hf (α + β) = pullback f hf α + pullback f hf β := by
  apply ContMDiffSection.ext
  intro x
  change (α (f x) + β (f x)).compContinuousLinearMap (mfderiv IM IN f x) =
    (α (f x)).compContinuousLinearMap (mfderiv IM IN f x) +
    (β (f x)).compContinuousLinearMap (mfderiv IM IN f x)
  exact ContinuousAlternatingMap.compContinuousLinearMap_add (α (f x)) (β (f x))
    (mfderiv IM IN f x)

theorem pullback_smul (c : ℝ) (f : M → N) (hf : ContMDiff IM IN ∞ f)
    (α : DifferentialForm IN N k) :
    pullback f hf (c • α) = c • pullback f hf α := by
  apply ContMDiffSection.ext
  intro x
  change (c • α (f x)).compContinuousLinearMap (mfderiv IM IN f x) =
    c • (α (f x)).compContinuousLinearMap (mfderiv IM IN f x)
  exact ContinuousAlternatingMap.compContinuousLinearMap_smul c (α (f x))
    (mfderiv IM IN f x)

noncomputable def pullbackLinearMap (f : M → N) (hf : ContMDiff IM IN ∞ f) (k : ℕ) :
    DifferentialForm IN N k →ₗ[ℝ] DifferentialForm IM M k :=
  { toFun := pullback f hf
    map_add' := pullback_add f hf
    map_smul' := fun c α => pullback_smul c f hf α }

theorem pullbackMap_id (α : DifferentialForm IM M k) :
    pullbackMap (ContMDiffMap.id (I := IM) (M := M) : C^∞⟮IM, M; IM, M⟯) α = α := by
  unfold pullbackMap ContMDiffMap.id
  exact pullback_id α

theorem pullbackMap_comp (f : C^∞⟮IM, M; IN, N⟯) (g : C^∞⟮IN, N; IP, P⟯)
    (η : DifferentialForm IP P k) :
    pullbackMap (ContMDiffMap.comp g f) η = pullbackMap f (pullbackMap g η) := by
  unfold pullbackMap ContMDiffMap.comp
  exact pullback_comp f.1 f.2 g.1 g.2 η

theorem pullbackMap_wedge (f : C^∞⟮IM, M; IN, N⟯)
    (α : DifferentialForm IN N k) (β : DifferentialForm IN N l) :
    pullbackMap f (DifferentialForm.wedge α β) =
      DifferentialForm.wedge (pullbackMap f α) (pullbackMap f β) := by
  simpa [pullbackMap] using pullback_wedge f.1 f.2 α β

theorem pullbackMap_add (f : C^∞⟮IM, M; IN, N⟯) (α β : DifferentialForm IN N k) :
    pullbackMap f (α + β) = pullbackMap f α + pullbackMap f β := by
  simpa [pullbackMap] using pullback_add f.1 f.2 α β

theorem pullbackMap_smul (c : ℝ) (f : C^∞⟮IM, M; IN, N⟯)
    (α : DifferentialForm IN N k) :
    pullbackMap f (c • α) = c • pullbackMap f α := by
  simpa [pullbackMap] using pullback_smul c f.1 f.2 α

noncomputable def pullbackMapLinear (f : C^∞⟮IM, M; IN, N⟯) (k : ℕ) :
    DifferentialForm IN N k →ₗ[ℝ] DifferentialForm IM M k :=
  { toFun := pullbackMap f
    map_add' := pullbackMap_add f
    map_smul' := fun c α => pullbackMap_smul c f α }

end DifferentialForm
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Tensor/Exterior/Pullback.lean ======

-- ====== begin DifferentialGeometry/Tensor/Exterior/Descent.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners Real F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {k : Nat} {f : M → N} {x : M}
  {α : ∀ y : N, TangentSpace J y [⋀^Fin k]→L[Real] Real}

private theorem alternating_pullback_inCoordinates (x₀ y : M)
    (hy : f y ∈ (trivializationAt F (TangentSpace J) (f x₀)).baseSet) :
    (trivializationAt (E [⋀^Fin k]→L[Real] Real)
      (Bundle.continuousAlternatingMap Real (Fin k) E (TangentSpace I) Real
        (Bundle.Trivial M Real)) x₀
      ⟨y, (α (f y)).compContinuousLinearMap (mfderiv I J f y)⟩).2 =
      ((trivializationAt (F [⋀^Fin k]→L[Real] Real)
        (Bundle.continuousAlternatingMap Real (Fin k) F (TangentSpace J) Real
          (Bundle.Trivial N Real)) (f x₀) ⟨f y, α (f y)⟩).2).compContinuousLinearMap
        (inTangentCoordinates I J id f (mfderiv I J f) x₀ y) := by
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  ext v
  simp only [ContinuousAlternatingMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, ContinuousLinearMap.coe_id', Function.comp_apply,
    id_eq, inTangentCoordinates, ContinuousLinearMap.inCoordinates]
  congr 1
  funext i
  exact ((trivializationAt F (TangentSpace J) (f x₀)).symmL_continuousLinearMapAt hy _).symm

theorem ContMDiffAt.alternating_pullback
    (hf : ContMDiffAt I J ∞ f x)
    (hα : ContMDiffAt J (J.prod 𝓘(Real, F [⋀^Fin k]→L[Real] Real)) ∞
      (fun y => (⟨y, α y⟩ : TotalSpace (F [⋀^Fin k]→L[Real] Real)
        (Bundle.continuousAlternatingMap Real (Fin k) F (TangentSpace J) Real
          (Bundle.Trivial N Real)))) (f x)) :
    ContMDiffAt I (I.prod 𝓘(Real, E [⋀^Fin k]→L[Real] Real)) ∞
      (fun y => (⟨y, (α (f y)).compContinuousLinearMap (mfderiv I J f y)⟩ :
        TotalSpace (E [⋀^Fin k]→L[Real] Real)
          (Bundle.continuousAlternatingMap Real (Fin k) E (TangentSpace I) Real
            (Bundle.Trivial M Real)))) x := by
  rw [contMDiffAt_section] at hα ⊢
  have hAc := hf.mfderiv_const (m := ∞) (by simp)
  have hαc := hα.comp x hf
  have hcomp := (ContinuousAlternatingMap.compContinuousLinearMapCLM_contMDiff_of_space_real
    (F₁ := E) (F₁' := F) (F₂ := Real) (ι := Fin k)).of_le (show (∞ : ℕ∞ω) ≤ ⊤ from le_top)
  have hcompAt := hcomp.contMDiffAt.comp x hAc
  have h := hcompAt.clm_apply hαc
  apply h.congr_of_eventuallyEq
  have hx := mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  filter_upwards [hf.continuousAt
    ((trivializationAt F (TangentSpace J) (f x)).open_baseSet.mem_nhds hx)] with y hy
  exact alternating_pullback_inCoordinates x y hy

namespace DifferentialGeometry.DifferentialForm

theorem pullback_ne_zero
    (α : DifferentialForm J N k) (f : M → N) (hf : ContMDiff I J ∞ f) (x : M)
    (hα : α (f x) ≠ 0) (hdf : Function.Surjective (mfderiv I J f x)) :
    pullback f hf α x ≠ 0 := by
  intro h
  apply hα
  ext v
  choose w hw using fun i => hdf (v i)
  have hv := congrArg (fun β : TangentSpace I x [⋀^Fin k]→L[Real] Real => β w) h
  simpa [pullback_apply, Function.comp_def, hw] using hv

end DifferentialGeometry.DifferentialForm


theorem IsLocalDiffeomorph.contMDiff_alternating_of_pullback
    (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f)
    (hα : ContMDiff I (I.prod 𝓘(Real, E [⋀^Fin k]→L[Real] Real)) ∞
      (fun y => (⟨y, (α (f y)).compContinuousLinearMap (mfderiv I J f y)⟩ :
        TotalSpace (E [⋀^Fin k]→L[Real] Real)
          (Bundle.continuousAlternatingMap Real (Fin k) E (TangentSpace I) Real
            (Bundle.Trivial M Real))))) :
    ContMDiff J (J.prod 𝓘(Real, F [⋀^Fin k]→L[Real] Real)) ∞
      (fun y => (⟨y, α y⟩ : TotalSpace (F [⋀^Fin k]→L[Real] Real)
        (Bundle.continuousAlternatingMap Real (Fin k) F (TangentSpace J) Real
          (Bundle.Trivial N Real)))) := by
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  let s := (hf x).localInverse
  have hs : ContMDiffAt J I ∞ s (f x) := (hf x).contMDiffAt_localInverse
  have h := hs.alternating_pullback (hα (s (f x)))
  apply h.congr_of_eventuallyEq
  have heq : f ∘ s =ᶠ[𝓝 (f x)] id := (hf x).localInverse_eventuallyEq_right
  have hdiff : ∀ᶠ z in 𝓝 (f x), MDifferentiableAt J I s z := by
    filter_upwards [(hf x).localInverse.open_source.mem_nhds
      (hf x).localInverse_mem_source] with z hz
    exact ((hf x).contMDiffOn_localInverse.contMDiffAt
      ((hf x).localInverse.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  filter_upwards [heq, heq.eventuallyEq_nhds, hdiff] with z hz hloc hsz
  congr 1
  ext v
  have hd : (mfderiv I J f (s z)).comp (mfderiv J I s z) = ContinuousLinearMap.id Real F := by
    rw [← mfderiv_comp z ((hf (s z)).mdifferentiableAt (by simp)) hsz,
      hloc.mfderiv_eq, mfderiv_id]
    rfl
  change α z v = α (f (s z)) (fun i => mfderiv I J f (s z) (mfderiv J I s z (v i)))
  have hv : (fun i => mfderiv I J f (s z) (mfderiv J I s z (v i))) = v := by
    funext i
    exact congrArg (fun L : F →L[Real] F => L (v i)) hd
  rw [hv]
  change f (s z) = z at hz
  have hαz := congrArg (fun z : N => (show F [⋀^Fin k]→L[Real] Real from α z)) hz
  exact congrArg (fun L : F [⋀^Fin k]→L[Real] Real => L v) hαz.symm

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

namespace DifferentialGeometry.DifferentialForm

private def localPush
    (β : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[Real] Real)
    (hf : IsLocalDiffeomorph I J ∞ f) (x : M) :
    TangentSpace J (f x) [⋀^Fin k]→L[Real] Real :=
  (β x).compContinuousLinearMap
    (hf.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
private theorem localPush_pullback
    (β : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[Real] Real)
    (hf : IsLocalDiffeomorph I J ∞ f) (x : M) :
    (localPush β hf x).compContinuousLinearMap (mfderiv I J f x) = β x := by
  ext v
  change β x (fun i => (hf.mfderivToContinuousLinearEquiv (by simp) x).symm
    (hf.mfderivToContinuousLinearEquiv (by simp) x (v i))) = β x v
  simp only [ContinuousLinearEquiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
private def descendedForm
    (β : DifferentialForm I M k)
    (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f) :
    ∀ y : N, TangentSpace J y [⋀^Fin k]→L[Real] Real := fun y =>
  (hsurj y).choose_spec ▸ localPush β hf (hsurj y).choose

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold J ∞ N] in
private theorem descendedForm_eq
    (β : DifferentialForm I M k)
    (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f)
    (hβ : ∀ x y : M, ∀ h : f x = f y,
      h ▸ (β x).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap =
        (β y).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) y).symm.toContinuousLinearMap)
    (x : M) : descendedForm β hf hsurj (f x) = localPush β hf x :=
  hβ _ _ (hsurj (f x)).choose_spec

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold J ∞ N] in
private theorem descendedForm_pullback
    (β : DifferentialForm I M k)
    (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f)
    (hβ : ∀ x y : M, ∀ h : f x = f y,
      h ▸ (β x).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap =
        (β y).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) y).symm.toContinuousLinearMap)
    (x : M) :
    (descendedForm β hf hsurj (f x)).compContinuousLinearMap (mfderiv I J f x) = β x := by
  rw [descendedForm_eq β hf hsurj hβ]
  exact localPush_pullback β hf x

set_option backward.isDefEq.respectTransparency false in
def descend
    (β : DifferentialForm I M k)
    (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f)
    (hβ : ∀ x y : M, ∀ h : f x = f y,
      h ▸ (β x).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap =
        (β y).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) y).symm.toContinuousLinearMap) :
    DifferentialForm J N k := by
  refine ⟨descendedForm β hf hsurj, hf.contMDiff_alternating_of_pullback hsurj ?_⟩
  have heq : (fun x => (⟨x, (descendedForm β hf hsurj (f x)).compContinuousLinearMap
      (mfderiv I J f x)⟩ : TotalSpace (E [⋀^Fin k]→L[Real] Real)
        (Bundle.continuousAlternatingMap Real (Fin k) E (TangentSpace I) Real
          (Bundle.Trivial M Real)))) = fun x => ⟨x, β x⟩ := by
    funext x
    rw [descendedForm_pullback β hf hsurj hβ]
  rw [heq]
  exact β.contMDiff_toFun

set_option backward.isDefEq.respectTransparency false in
theorem descend_pullback
    (β : DifferentialForm I M k)
    (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f)
    (hβ : ∀ x y : M, ∀ h : f x = f y,
      h ▸ (β x).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap =
        (β y).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) y).symm.toContinuousLinearMap) :
    pullback f hf.contMDiff (descend β hf hsurj hβ) = β := by
  apply ContMDiffSection.ext
  intro x
  exact descendedForm_pullback β hf hsurj hβ x


set_option backward.isDefEq.respectTransparency false in
theorem descend_ne_zero
    (β : DifferentialForm I M k)
    (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f)
    (hβ : ∀ x y : M, ∀ h : f x = f y,
      h ▸ (β x).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap =
        (β y).compContinuousLinearMap (hf.mfderivToContinuousLinearEquiv (by simp) y).symm.toContinuousLinearMap)
    (hne : ∀ x, β x ≠ 0) (y : N) : descend β hf hsurj hβ y ≠ 0 := by
  obtain ⟨x, rfl⟩ := hsurj y
  intro h
  apply hne x
  have hp := descendedForm_pullback β hf hsurj hβ x
  change (descend β hf hsurj hβ (f x)).compContinuousLinearMap (mfderiv I J f x) = β x at hp
  rw [h] at hp
  exact hp.symm.trans (by ext v; simp)

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
private theorem cast_continuousLinearEquiv_apply
    {y z : N} (hyz : y = z) (x : M)
    (D : TangentSpace I x ≃L[Real] TangentSpace J y) (v : TangentSpace I x) :
    (hyz ▸ D) v = hyz ▸ D v := by
  cases hyz
  rfl

omit [IsManifold J ∞ N] in
private theorem cast_tangent_eq_of_heq
    {y z : N} (hyz : y = z)
    (v : TangentSpace J y) (w : TangentSpace J z) (hvw : HEq v w) : hyz ▸ v = w := by
  cases hyz
  exact eq_of_heq hvw

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
private theorem cast_localPush_apply
    (β : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[Real] Real)
    (hf : IsLocalDiffeomorph I J ∞ f) (x : M) {y : N} (hxy : f x = y)
    (v : Fin k → TangentSpace J y) :
    (hxy ▸ localPush β hf x) v =
      β x (fun i => (hxy ▸ hf.mfderivToContinuousLinearEquiv (by simp) x).symm (v i)) := by
  cases hxy
  rfl

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
theorem comp_inverse_mfderiv_eq_of_fiber_preserving
    (β : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[Real] Real)
    (hf : IsLocalDiffeomorph I J ∞ f)
    (Phi : M ≃ₘ⟮I, I⟯ M) (hcomp : f ∘ (Phi : M → M) = f)
    (hβ : ∀ x (v : Fin k → TangentSpace I x),
      β (Phi x) (fun i => mfderiv I I Phi x (v i)) = β x v)
    (x : M) :
    congrFun hcomp x ▸
      (β (Phi x)).compContinuousLinearMap
        (hf.mfderivToContinuousLinearEquiv (by simp) (Phi x)).symm.toContinuousLinearMap =
      (β x).compContinuousLinearMap
        (hf.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap := by
  let hmap : f (Phi x) = f x := congrFun hcomp x
  let A : TangentSpace I (Phi x) ≃L[Real] TangentSpace J (f x) :=
    hmap ▸ hf.mfderivToContinuousLinearEquiv (by simp) (Phi x)
  let B : TangentSpace I x ≃L[Real] TangentSpace J (f x) :=
    hf.mfderivToContinuousLinearEquiv (by simp) x
  let C : TangentSpace I x ≃L[Real] TangentSpace I (Phi x) :=
    Phi.mfderivToContinuousLinearEquiv (by simp) x
  have hchain := mfderiv_comp x
    (hf.contMDiff.mdifferentiableAt (by simp))
    (Phi.contMDiff.mdifferentiableAt (by simp))
  rw [hcomp] at hchain
  have hAC (u : TangentSpace I x) : A (C u) = B u := by
    have hu := ContinuousLinearMap.ext_iff.mp hchain u
    change A (C u) = B u
    dsimp only [A, B, C]
    rw [cast_continuousLinearEquiv_apply]
    exact cast_tangent_eq_of_heq hmap _ _ (heq_of_eq hu.symm)
  have hinv (v : TangentSpace J (f x)) : A.symm v = C (B.symm v) := by
    apply A.injective
    rw [A.apply_symm_apply, hAC, B.apply_symm_apply]
  change congrFun hcomp x ▸ localPush β hf (Phi x) = localPush β hf x
  ext v
  rw [cast_localPush_apply]
  change β (Phi x) (fun i => A.symm (v i)) = β x (fun i => B.symm (v i))
  simp only [hinv]
  exact hβ x (fun i => B.symm (v i))


theorem pullback_injective
    (f : M → N) (hf : ContMDiff I J ∞ f) (hsurj : Function.Surjective f)
    (hdf : ∀ x, Function.Surjective (mfderiv I J f x)) :
    Function.Injective (pullback f hf : DifferentialForm J N k → DifferentialForm I M k) := by
  intro α β h
  apply ContMDiffSection.ext
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  ext v
  choose w hw using fun i => hdf x (v i)
  have hx := congrArg (fun form : DifferentialForm I M k => form x) h
  have hv := congrArg (fun form : TangentSpace I x [⋀^Fin k]→L[Real] Real => form w) hx
  simpa [pullback_apply, Function.comp_def, hw] using hv

theorem eq_descend_of_pullback_eq
    (β : DifferentialForm I M k)
    (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f)
    (hβ : ∀ x y : M, ∀ h : f x = f y,
      h ▸ (β x).compContinuousLinearMap
          (hf.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap =
        (β y).compContinuousLinearMap
          (hf.mfderivToContinuousLinearEquiv (by simp) y).symm.toContinuousLinearMap)
    (α : DifferentialForm J N k) (hα : pullback f hf.contMDiff α = β) :
    α = descend β hf hsurj hβ := by
  apply pullback_injective f hf.contMDiff hsurj
    (fun x => (hf.mfderivToContinuousLinearEquiv (by simp) x).surjective)
  rw [hα, descend_pullback]

end DifferentialGeometry.DifferentialForm
end
end
-- ====== end DifferentialGeometry/Tensor/Exterior/Descent.lean ======

-- ====== begin DifferentialGeometry/Tensor/Exterior/Diffeomorph.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners Real F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

namespace Diffeomorph

theorem exists_nonvanishing_differentialForm_iff (e : M ≃ₘ⟮I, J⟯ N) (k : Nat) :
    (∃ α : DifferentialGeometry.DifferentialForm I M k, ∀ x, α x ≠ 0) ↔
    (∃ β : DifferentialGeometry.DifferentialForm J N k, ∀ y, β y ≠ 0) := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨DifferentialGeometry.DifferentialForm.pullback e.symm e.symm.contMDiff α, fun y => ?_⟩
    exact DifferentialGeometry.DifferentialForm.pullback_ne_zero α e.symm e.symm.contMDiff y
      (hα _) (e.symm.mfderivToContinuousLinearEquiv (by simp) y).surjective
  · rintro ⟨β, hβ⟩
    refine ⟨DifferentialGeometry.DifferentialForm.pullback e e.contMDiff β, fun x => ?_⟩
    exact DifferentialGeometry.DifferentialForm.pullback_ne_zero β e e.contMDiff x
      (hβ _) (e.mfderivToContinuousLinearEquiv (by simp) x).surjective

end Diffeomorph
end
end
-- ====== end DifferentialGeometry/Tensor/Exterior/Diffeomorph.lean ======

-- ====== begin DifferentialGeometry/Tensor/Alternating/Determinant.lean ======
section


namespace AlternatingMap

theorem map_linearMap_eq_det_mul {R E ι : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [Finite ι] (b : Module.Basis ι R E) (α : E [⋀^ι]→ₗ[R] R)
    (f : E →ₗ[R] E) (v : ι → E) : α (f ∘ v) = LinearMap.det f * α v := by
  classical
  let _ := Fintype.ofFinite ι
  rw [α.eq_smul_basis_det b]
  simp only [smul_apply, smul_eq_mul, Module.Basis.det_comp]
  exact mul_left_comm _ _ _

end AlternatingMap
end
-- ====== end DifferentialGeometry/Tensor/Alternating/Determinant.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Cylinder/TangentFraming.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace Real A]
  {n : Nat} [Fact (Module.finrank Real A = n + 1)]

private theorem sphere_inner_self (y : Metric.sphere (0 : A) 1) :
    inner Real (y : A) (y : A) = 1 := by
  rw [real_inner_self_eq_norm_sq, (mem_sphere_zero_iff_norm.mp y.2)]
  norm_num

private theorem sphere_inner_dIncl (y : Metric.sphere (0 : A) 1)
    (v : TangentSpace (𝓡 n) y) : inner Real (y : A) (dIncl (n := n) y v) = 0 := by
  rw [← dInclEquiv_coe (n := n) y]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (dInclEquiv (n := n) y v).property

private def cylinderTangentFramingMap (x : Metric.sphere (0 : A) 1 × Real) :
    TangentSpace ((𝓡 n).prod 𝓘(Real, Real)) x →L[Real] A :=
  (dIncl (n := n) x.1).coprod ((ContinuousLinearMap.id Real Real).smulRight (x.1 : A))

private theorem cylinderTangentFramingMap_apply (x : Metric.sphere (0 : A) 1 × Real)
    (v : TangentSpace ((𝓡 n).prod 𝓘(Real, Real)) x) :
    cylinderTangentFramingMap x v = dIncl (n := n) x.1 v.1 + v.2 • (x.1 : A) := rfl

private theorem cylinderTangentFramingMap_inner (x : Metric.sphere (0 : A) 1 × Real)
    (v : TangentSpace ((𝓡 n).prod 𝓘(Real, Real)) x) :
    inner Real (x.1 : A) (cylinderTangentFramingMap x v) = v.2 := by
  rw [cylinderTangentFramingMap_apply, inner_add_right, inner_smul_right]
  erw [sphere_inner_dIncl, sphere_inner_self]
  simp only [mul_one, zero_add]

private theorem cylinderTangentFramingMap_bijective (x : Metric.sphere (0 : A) 1 × Real) :
    Function.Bijective (cylinderTangentFramingMap (n := n) x) := by
  constructor
  · intro u v huv
    have hs : u.2 = v.2 := by
      rw [← cylinderTangentFramingMap_inner x u, ← cylinderTangentFramingMap_inner x v, huv]
    apply Prod.ext
    · apply injective_mvfderiv_subtypeVal_sphere x.1
      have h := huv
      rw [cylinderTangentFramingMap_apply, cylinderTangentFramingMap_apply, hs] at h
      exact add_right_cancel h
    · exact hs
  · intro w
    let a := inner Real (x.1 : A) w
    have hz : w - a • (x.1 : A) ∈ (Real ∙ (x.1 : A))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        inner_smul_right, sphere_inner_self, mul_one]
      exact sub_self a
    let v := (dInclEquiv (n := n) x.1).symm ⟨w - a • (x.1 : A), hz⟩
    refine ⟨(v, a), ?_⟩
    change dIncl (n := n) x.1 v + a • (x.1 : A) = w
    rw [← dInclEquiv_coe (n := n) x.1]
    have hv : (dInclEquiv (n := n) x.1) v = ⟨w - a • (x.1 : A), hz⟩ :=
      (dInclEquiv (n := n) x.1).apply_symm_apply _
    rw [hv]
    exact sub_add_cancel w (a • (x.1 : A))

def cylinderTangentFraming (x : Metric.sphere (0 : A) 1 × Real) :
    TangentSpace ((𝓡 n).prod 𝓘(Real, Real)) x ≃L[Real] A := by
  let _ : FiniteDimensional Real A :=
    FiniteDimensional.of_finrank_eq_succ (Fact.out : Module.finrank Real A = n + 1)
  let _ : FiniteDimensional Real (TangentSpace ((𝓡 n).prod 𝓘(Real, Real)) x) :=
    inferInstanceAs (FiniteDimensional Real (EuclideanSpace Real (Fin n) × Real))
  let _ : T2Space (TangentSpace ((𝓡 n).prod 𝓘(Real, Real)) x) :=
    inferInstanceAs (T2Space (EuclideanSpace Real (Fin n) × Real))
  exact LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective (cylinderTangentFramingMap x).toLinearMap
      (cylinderTangentFramingMap_bijective x))

@[simp] theorem cylinderTangentFraming_apply (x : Metric.sphere (0 : A) 1 × Real)
    (v : TangentSpace ((𝓡 n).prod 𝓘(Real, Real)) x) :
    cylinderTangentFraming x v = dIncl (n := n) x.1 v.1 + v.2 • (x.1 : A) := rfl


theorem cylinderTangentFraming_contMDiff :
    ContMDiff ((𝓡 n).prod 𝓘(Real, Real)).tangent 𝓘(Real, A) ∞
      (fun v : TangentBundle ((𝓡 n).prod 𝓘(Real, Real))
          (Metric.sphere (0 : A) 1 × Real) => cylinderTangentFraming v.proj v.2) := by
  have hsplit := contMDiff_equivTangentBundleProd (n := ∞)
    (I := 𝓡 n) (M := Metric.sphere (0 : A) 1) (I' := 𝓘(Real, Real)) (M' := Real)
  have hsphere : ContMDiff ((𝓡 n).prod 𝓘(Real, Real)).tangent (𝓡 n).tangent ∞
      (fun v : TangentBundle ((𝓡 n).prod 𝓘(Real, Real))
        (Metric.sphere (0 : A) 1 × Real) =>
        (⟨v.proj.1, v.2.1⟩ : TangentBundle (𝓡 n) (Metric.sphere (0 : A) 1))) :=
    contMDiff_fst.comp hsplit
  have hreal : ContMDiff ((𝓡 n).prod 𝓘(Real, Real)).tangent 𝓘(Real, Real).tangent ∞
      (fun v : TangentBundle ((𝓡 n).prod 𝓘(Real, Real))
        (Metric.sphere (0 : A) 1 × Real) =>
        (⟨v.proj.2, v.2.2⟩ : TangentBundle 𝓘(Real, Real) Real)) :=
    contMDiff_snd.comp hsplit
  have hinc := (show ContMDiff (𝓡 n) 𝓘(Real, A) ∞
      (Subtype.val : Metric.sphere (0 : A) 1 → A) from contMDiff_coe_sphere).contMDiff_tangentMap
    (m := ∞) (by simp)
  have hhor : ContMDiff ((𝓡 n).prod 𝓘(Real, Real)).tangent 𝓘(Real, A) ∞
      (fun v : TangentBundle ((𝓡 n).prod 𝓘(Real, Real))
        (Metric.sphere (0 : A) 1 × Real) => dIncl (n := n) v.proj.1 v.2.1) := by
    exact (contMDiff_snd_tangentBundle_modelSpace A 𝓘(Real, A)).comp
      (hinc.comp hsphere)
  have hver : ContMDiff ((𝓡 n).prod 𝓘(Real, Real)).tangent 𝓘(Real, Real) ∞
      (fun v : TangentBundle ((𝓡 n).prod 𝓘(Real, Real))
        (Metric.sphere (0 : A) 1 × Real) => v.2.2) :=
    (contMDiff_snd_tangentBundle_modelSpace Real 𝓘(Real, Real)).comp hreal
  have hbase : ContMDiff ((𝓡 n).prod 𝓘(Real, Real)).tangent 𝓘(Real, A) ∞
      (fun v : TangentBundle ((𝓡 n).prod 𝓘(Real, Real))
        (Metric.sphere (0 : A) 1 × Real) => (v.proj.1 : A)) :=
    contMDiff_coe_sphere.comp ((contMDiff_proj (TangentSpace (𝓡 n))).comp hsphere)
  exact hhor.add (hver.smul hbase)


theorem cylinderTangentFraming_prodCongr (e : A ≃ₗᵢ[Real] A)
    (psi : Real ≃ₘ⟮𝓘(Real, Real), 𝓘(Real, Real)⟯ Real)
    (x : Metric.sphere (0 : A) 1 × Real)
    (v : TangentSpace ((𝓡 n).prod 𝓘(Real, Real)) x) :
    let _ : FiniteDimensional Real A :=
      FiniteDimensional.of_finrank_eq_succ (Fact.out : Module.finrank Real A = n + 1)
    cylinderTangentFraming ((sphereDiffeo (n := n) e).prodCongr psi x)
      (mfderiv ((𝓡 n).prod 𝓘(Real, Real)) ((𝓡 n).prod 𝓘(Real, Real))
        ((sphereDiffeo (n := n) e).prodCongr psi) x v) =
      e (dIncl (n := n) x.1 v.1 +
        (show Real from mfderiv 𝓘(Real, Real) 𝓘(Real, Real) psi x.2 v.2) • (x.1 : A)) := by
  let _ : FiniteDimensional Real A :=
    FiniteDimensional.of_finrank_eq_succ (Fact.out : Module.finrank Real A = n + 1)
  dsimp only
  rw [cylinderTangentFraming_apply]
  change dIncl (n := n) (sphereDiffeo (n := n) e x.1)
    (mfderiv ((𝓡 n).prod 𝓘(Real, Real)) ((𝓡 n).prod 𝓘(Real, Real))
      (Prod.map (sphereDiffeo (n := n) e) psi) x v).1 +
    (mfderiv ((𝓡 n).prod 𝓘(Real, Real)) ((𝓡 n).prod 𝓘(Real, Real))
      (Prod.map (sphereDiffeo (n := n) e) psi) x v).2 •
      (sphereDiffeo (n := n) e x.1 : A) = _
  rw [mfderiv_prodMap ((sphereDiffeo (n := n) e).contMDiff.mdifferentiableAt (by simp))
    (psi.contMDiff.mdifferentiableAt (by simp))]
  erw [mfderiv_incl_sphereDiffeo]
  rw [sphereDiffeo_coe, map_add]
  erw [map_smul]
  rfl

theorem cylinderTangentFraming_hom_contMDiff :
    ContMDiff ((𝓡 n).prod 𝓘(Real, Real))
      (((𝓡 n).prod 𝓘(Real, Real)).prod
        𝓘(Real, (EuclideanSpace Real (Fin n) × Real) →L[Real] A)) ∞
      (fun x : Metric.sphere (0 : A) 1 × Real =>
        (⟨x, (cylinderTangentFraming x).toContinuousLinearMap⟩ :
          TotalSpace ((EuclideanSpace Real (Fin n) × Real) →L[Real] A)
            (fun x => TangentSpace ((𝓡 n).prod 𝓘(Real, Real)) x →L[Real]
              Bundle.Trivial (Metric.sphere (0 : A) 1 × Real) A x))) := by
  apply ContMDiff.clm_bundle_of_map
  intro v
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiff_proj (TangentSpace ((𝓡 n).prod 𝓘(Real, Real))) v, ?_⟩
  exact cylinderTangentFraming_contMDiff v


def cylinderDifferentialForm {k : Nat} (α : A [⋀^Fin k]→L[Real] Real) :
    DifferentialForm ((𝓡 n).prod 𝓘(Real, Real)) (Metric.sphere (0 : A) 1 × Real) k := by
  refine ⟨fun x => α.compContinuousLinearMap (cylinderTangentFraming x).toContinuousLinearMap, ?_⟩
  have hα : ContMDiff ((𝓡 n).prod 𝓘(Real, Real))
      (((𝓡 n).prod 𝓘(Real, Real)).prod 𝓘(Real, A [⋀^Fin k]→L[Real] Real)) ∞
      (fun x : Metric.sphere (0 : A) 1 × Real =>
        (⟨x, α⟩ : TotalSpace (A [⋀^Fin k]→L[Real] Real)
          (Bundle.continuousAlternatingMap Real (Fin k) A
            (Bundle.Trivial (Metric.sphere (0 : A) 1 × Real) A) Real
              (Bundle.Trivial (Metric.sphere (0 : A) 1 × Real) Real)))) := by
    intro x
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    have heq : (fun y : Metric.sphere (0 : A) 1 × Real =>
        (trivializationAt (A [⋀^Fin k]→L[Real] Real)
          (Bundle.continuousAlternatingMap Real (Fin k) A
            (Bundle.Trivial (Metric.sphere (0 : A) 1 × Real) A) Real
              (Bundle.Trivial (Metric.sphere (0 : A) 1 × Real) Real)) x ⟨y, α⟩).2) =
        fun _ => α := by
      funext y
      rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
      ext v
      simp [ContinuousAlternatingMap.inCoordinates]
    rw [heq]
    exact contMDiffAt_const
  exact hα.alternating_bundle_comp cylinderTangentFraming_hom_contMDiff

@[simp] theorem cylinderDifferentialForm_apply {k : Nat}
    (α : A [⋀^Fin k]→L[Real] Real) (x : Metric.sphere (0 : A) 1 × Real)
    (v : Fin k → TangentSpace ((𝓡 n).prod 𝓘(Real, Real)) x) :
    cylinderDifferentialForm α x v = α (fun i => cylinderTangentFraming x (v i)) := rfl

theorem cylinderDifferentialForm_ne_zero {k : Nat}
    (α : A [⋀^Fin k]→L[Real] Real) (hα : α ≠ 0)
    (x : Metric.sphere (0 : A) 1 × Real) : cylinderDifferentialForm (n := n) α x ≠ 0 := by
  intro h
  apply hα
  ext v
  have hv := congrArg (fun β : TangentSpace ((𝓡 n).prod 𝓘(Real, Real)) x [⋀^Fin k]→L[Real] Real =>
    β (fun i => (cylinderTangentFraming x).symm (v i))) h
  simpa [cylinderDifferentialForm_apply] using hv

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Cylinder/TangentFraming.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/CylinderOrientation.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle
open scoped Manifold ContDiff

namespace ContinuousAlternatingMap

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace Real V] [Finite ι]

private theorem eq_smul_of_basis (b : Module.Basis ι Real V)
    (α β : V [⋀^ι]→L[Real] Real) (hα : α ≠ 0) :
    β = (β b / α b) • α := by
  classical
  let _ := Fintype.ofFinite ι
  have ha : α b ≠ 0 := by
    apply (α.toAlternatingMap.map_basis_ne_zero_iff b).mpr
    intro h
    apply hα
    ext v
    exact congrArg (fun γ : V [⋀^ι]→ₗ[Real] Real => γ v) h
  have hβ := β.toAlternatingMap.eq_smul_basis_det b
  have hα' := α.toAlternatingMap.eq_smul_basis_det b
  ext v
  have hb := congrArg (fun γ : V [⋀^ι]→ₗ[Real] Real => γ v) hβ
  have ha' := congrArg (fun γ : V [⋀^ι]→ₗ[Real] Real => γ v) hα'
  change β v = β b * b.det v at hb
  change α v = α b * b.det v at ha'
  change β v = β b / α b * α v
  rw [hb, ha']
  field_simp

end ContinuousAlternatingMap

section

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]

private theorem exists_eq_zero_of_continuous_eq_neg {f : X → Real}
    (hf : Continuous f) (x y : X) (hxy : f y = -f x) :
    ∃ z, f z = 0 := by
  rcases le_total (f x) 0 with hx | hx
  · exact intermediate_value_univ x y hf ⟨hx, by rw [hxy]; exact neg_nonneg.mpr hx⟩
  · exact intermediate_value_univ y x hf ⟨by rw [hxy]; exact neg_nonpos.mpr hx, hx⟩

private theorem ne_neg_of_continuous_ne_zero {f : X → Real}
    (hf : Continuous f) (hne : ∀ z, f z ≠ 0) (x y : X) :
    f y ≠ -f x := by
  intro hxy
  obtain ⟨z, hz⟩ := exists_eq_zero_of_continuous_eq_neg hf x y hxy
  exact hne z hz

end

namespace DifferentialGeometry.Geometry

private instance euclideanThreeFinrank :
    Fact (Module.finrank Real (EuclideanSpace Real (Fin 3)) = 2 + 1) := ⟨by simp⟩

private theorem alternating_three_apply_neg
    (α : EuclideanSpace Real (Fin 3) [⋀^Fin 3]→L[Real] Real)
    (v : Fin 3 → EuclideanSpace Real (Fin 3)) : α (fun i => -v i) = -α v := by
  simpa [show (-1 : Real) ^ 3 = -1 by norm_num] using
    α.map_smul_univ (fun _ => (-1 : Real)) v

private theorem alternating_three_apply_reflection
    (α : EuclideanSpace Real (Fin 3) [⋀^Fin 3]→L[Real] Real)
    {y : EuclideanSpace Real (Fin 3)} (hy : y ≠ 0)
    (v : Fin 3 → EuclideanSpace Real (Fin 3)) :
    α (fun i => (Real ∙ y).reflection (v i)) = α v := by
  have h := α.toAlternatingMap.map_linearMap_eq_det_mul
    (EuclideanSpace.basisFun (Fin 3) Real).toBasis (Real ∙ y).reflection.toLinearMap v
  rw [Submodule.det_reflection, Submodule.finrank_orthogonal_span_singleton (n := 2) hy] at h
  simpa [Function.comp_def] using h

private theorem exists_nonzero_alternating_three :
    ∃ α : EuclideanSpace Real (Fin 3) [⋀^Fin 3]→L[Real] Real, α ≠ 0 := by
  let b := (EuclideanSpace.basisFun (Fin 3) Real).toBasis
  let α : EuclideanSpace Real (Fin 3) [⋀^Fin 3]→L[Real] Real :=
    { b.det with cont := b.continuous_toMatrix.matrix_det }
  refine ⟨α, ?_⟩
  intro h
  have hv := congrArg (fun β : EuclideanSpace Real (Fin 3) [⋀^Fin 3]→L[Real] Real => β b) h
  change b.det b = 0 at hv
  exact one_ne_zero (b.det_self.symm.trans hv)



theorem cylinderTangentFraming_antipodal
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
    (v : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) x) :
    cylinderTangentFraming (cylinderAntipodalDiffeomorph x)
      (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) ((𝓡 2).prod 𝓘(Real, Real))
        cylinderAntipodalDiffeomorph x v) = -cylinderTangentFraming x v := by
  change cylinderTangentFraming
    ((sphereDiffeo (n := 2) (LinearIsometryEquiv.neg Real)).prodCongr
      (Diffeomorph.refl 𝓘(Real, Real) Real ∞) x)
    (mfderiv _ _ ((sphereDiffeo (n := 2) (LinearIsometryEquiv.neg Real)).prodCongr
      (Diffeomorph.refl 𝓘(Real, Real) Real ∞)) x v) = _
  rw [cylinderTangentFraming_prodCongr]
  change -(dIncl (n := 2) x.1 v.1 + (show Real from mfderiv 𝓘(Real, Real) 𝓘(Real, Real) id x.2 v.2) • (x.1 : _)) = _
  rw [mfderiv_id, cylinderTangentFraming_apply]
  rfl

theorem cylinderTangentFraming_diagonal
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
    (v : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) x) :
    cylinderTangentFraming (cylinderDiagonalDiffeomorph x)
      (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) ((𝓡 2).prod 𝓘(Real, Real))
        cylinderDiagonalDiffeomorph x v) =
      -dIncl (n := 2) x.1 v.1 + v.2 • (x.1 : EuclideanSpace Real (Fin 3)) := by
  change cylinderTangentFraming
    ((sphereDiffeo (n := 2) (LinearIsometryEquiv.neg Real)).prodCongr
      (ContinuousLinearEquiv.neg Real).toDiffeomorph x)
    (mfderiv _ _ ((sphereDiffeo (n := 2) (LinearIsometryEquiv.neg Real)).prodCongr
      (ContinuousLinearEquiv.neg Real).toDiffeomorph) x v) = _
  rw [cylinderTangentFraming_prodCongr]
  change -(dIncl (n := 2) x.1 v.1 +
    (show Real from mfderiv 𝓘(Real, Real) 𝓘(Real, Real) (fun t : Real => -t) x.2 v.2) • (x.1 : _)) = _
  have hneg : mfderiv 𝓘(Real, Real) 𝓘(Real, Real) (fun t : Real => -t) x.2 =
      -(ContinuousLinearMap.id Real Real) := by
    rw [mfderiv_eq_fderiv]
    change fderiv Real (-id) x.2 = _
    rw [fderiv_neg, fderiv_id]
  erw [hneg]
  change -(dIncl (n := 2) x.1 v.1 + (-v.2) • (x.1 : EuclideanSpace Real (Fin 3))) = _
  rw [neg_smul, neg_add, neg_neg]


theorem cylinderTangentFraming_diagonal_reflection
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
    (v : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) x) :
    cylinderTangentFraming (cylinderDiagonalDiffeomorph x)
      (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) ((𝓡 2).prod 𝓘(Real, Real))
        cylinderDiagonalDiffeomorph x v) =
      (Real ∙ (x.1 : EuclideanSpace Real (Fin 3))).reflection (cylinderTangentFraming x v) := by
  rw [cylinderTangentFraming_diagonal, cylinderTangentFraming_apply, map_add, map_smul]
  have hh : dIncl (n := 2) x.1 v.1 ∈ (Real ∙ (x.1 : EuclideanSpace Real (Fin 3)))ᗮ := by
    erw [← dInclEquiv_coe (n := 2) x.1]
    exact (dInclEquiv (n := 2) x.1 v.1).property
  rw [Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hh,
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)]

theorem cylinderDifferentialForm_antipodal
    (α : EuclideanSpace Real (Fin 3) [⋀^Fin 3]→L[Real] Real)
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
    (v : Fin 3 → TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) x) :
    cylinderDifferentialForm α (cylinderAntipodalDiffeomorph x)
      (fun i => mfderiv ((𝓡 2).prod 𝓘(Real, Real)) ((𝓡 2).prod 𝓘(Real, Real))
        cylinderAntipodalDiffeomorph x (v i)) = -cylinderDifferentialForm α x v := by
  simp only [cylinderDifferentialForm_apply, cylinderTangentFraming_antipodal]
  exact alternating_three_apply_neg α _

theorem cylinderDifferentialForm_diagonal
    (α : EuclideanSpace Real (Fin 3) [⋀^Fin 3]→L[Real] Real)
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
    (v : Fin 3 → TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) x) :
    cylinderDifferentialForm α (cylinderDiagonalDiffeomorph x)
      (fun i => mfderiv ((𝓡 2).prod 𝓘(Real, Real)) ((𝓡 2).prod 𝓘(Real, Real))
        cylinderDiagonalDiffeomorph x (v i)) = cylinderDifferentialForm α x v := by
  simp only [cylinderDifferentialForm_apply, cylinderTangentFraming_diagonal_reflection]
  have hx : (x.1 : EuclideanSpace Real (Fin 3)) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp x.1.2]; norm_num)
  exact alternating_three_apply_reflection α hx _


private abbrev Cylinder := Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real
private abbrev CylinderModel := (𝓡 2).prod 𝓘(Real, Real)
private abbrev CylinderModelSpace := EuclideanSpace Real (Fin 2) × Real
private abbrev Ambient := EuclideanSpace Real (Fin 3)
private abbrev CylinderTopForm := DifferentialForm CylinderModel Cylinder 3

private theorem cylinder_inverse_framing_contMDiff :
    ContMDiff CylinderModel (CylinderModel.prod 𝓘(Real, Ambient →L[Real] CylinderModelSpace)) ∞
      (fun x : Cylinder => (⟨x, (cylinderTangentFraming x).symm.toContinuousLinearMap⟩ :
        TotalSpace (Ambient →L[Real] CylinderModelSpace)
          (fun x => Bundle.Trivial Cylinder Ambient x →L[Real] TangentSpace CylinderModel x))) := by
  simpa only [ContinuousLinearMap.inverse_equiv] using
    cylinderTangentFraming_hom_contMDiff.clm_bundle_inverse
      (fun _ => ContinuousLinearMap.isInvertible_equiv)

private theorem cylinder_form_ambient_continuous (β : CylinderTopForm) :
    Continuous (fun x : Cylinder => (show Ambient [⋀^Fin 3]→L[Real] Real from
      (β x).compContinuousLinearMap (cylinderTangentFraming x).symm.toContinuousLinearMap)) := by
  have h := β.contMDiff_toFun.alternating_bundle_comp cylinder_inverse_framing_contMDiff
  have hsmooth : ContMDiff CylinderModel 𝓘(Real, Ambient [⋀^Fin 3]→L[Real] Real) ∞
      (fun x : Cylinder => (show Ambient [⋀^Fin 3]→L[Real] Real from
        (β x).compContinuousLinearMap (cylinderTangentFraming x).symm.toContinuousLinearMap)) := by
    intro x
    have hx := (contMDiffAt_totalSpace.mp (h x)).2
    apply hx.congr_of_eventuallyEq
    filter_upwards [] with y
    rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
    ext v
    simp [ContinuousAlternatingMap.inCoordinates]
    rfl
  exact hsmooth.continuous

private def cylinderFormCoefficient (α : Ambient [⋀^Fin 3]→L[Real] Real) (β : CylinderTopForm)
    (x : Cylinder) : Real :=
  (β x) (fun i => (cylinderTangentFraming x).symm ((EuclideanSpace.basisFun (Fin 3) Real) i)) /
    α (EuclideanSpace.basisFun (Fin 3) Real)

private theorem cylinderFormCoefficient_continuous
    (α : Ambient [⋀^Fin 3]→L[Real] Real) (β : CylinderTopForm) :
    Continuous (cylinderFormCoefficient α β) := by
  have hfield := cylinder_form_ambient_continuous β
  have heval : Continuous (fun x =>
      ((β x).compContinuousLinearMap (cylinderTangentFraming x).symm.toContinuousLinearMap)
        (EuclideanSpace.basisFun (Fin 3) Real)) :=
    hfield.eval continuous_const
  exact heval.div_const _

private theorem cylinder_top_form_eq_coefficient_smul
    (α : Ambient [⋀^Fin 3]→L[Real] Real) (hα : α ≠ 0) (β : CylinderTopForm) (x : Cylinder) :
    β x = cylinderFormCoefficient α β x • cylinderDifferentialForm α x := by
  have h := ContinuousAlternatingMap.eq_smul_of_basis (EuclideanSpace.basisFun (Fin 3) Real).toBasis
    α ((β x).compContinuousLinearMap (cylinderTangentFraming x).symm.toContinuousLinearMap) hα
  ext v
  have hv := congrArg (fun γ : Ambient [⋀^Fin 3]→L[Real] Real =>
    γ (fun i => cylinderTangentFraming x (v i))) h
  simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    cylinderFormCoefficient, cylinderDifferentialForm_apply, Function.comp_def,
    OrthonormalBasis.coe_toBasis] using hv

private theorem cylinderFormCoefficient_ne_zero
    (α : Ambient [⋀^Fin 3]→L[Real] Real) (hα : α ≠ 0) (β : CylinderTopForm)
    (hβ : ∀ x, β x ≠ 0) (x : Cylinder) : cylinderFormCoefficient α β x ≠ 0 := by
  intro hzero
  apply hβ x
  rw [cylinder_top_form_eq_coefficient_smul α hα β x, hzero, zero_smul]

private theorem cylinderFormCoefficient_antipodal
    (α : Ambient [⋀^Fin 3]→L[Real] Real) (hα : α ≠ 0) (β : CylinderTopForm)
    (hinv : ∀ (x : Cylinder) (v : Fin 3 → TangentSpace CylinderModel x),
      β (cylinderAntipodalDiffeomorph x)
        (fun i => mfderiv CylinderModel CylinderModel cylinderAntipodalDiffeomorph x (v i)) = β x v)
    (x : Cylinder) :
    cylinderFormCoefficient α β (cylinderAntipodalDiffeomorph x) =
      -cylinderFormCoefficient α β x := by
  let b := (EuclideanSpace.basisFun (Fin 3) Real).toBasis
  have hb : α b ≠ 0 := by
    apply (α.toAlternatingMap.map_basis_ne_zero_iff b).mpr
    intro h
    apply hα
    ext v
    exact congrArg (fun γ : Ambient [⋀^Fin 3]→ₗ[Real] Real => γ v) h
  let v : Fin 3 → TangentSpace CylinderModel x :=
    fun i => (cylinderTangentFraming x).symm (b i)
  have h := hinv x v
  rw [cylinder_top_form_eq_coefficient_smul α hα β (cylinderAntipodalDiffeomorph x),
    cylinder_top_form_eq_coefficient_smul α hα β x,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    cylinderDifferentialForm_antipodal] at h
  have hv : cylinderDifferentialForm α x v = α b := by
    simp only [cylinderDifferentialForm_apply, v, ContinuousLinearEquiv.apply_symm_apply]
  rw [hv] at h
  change cylinderFormCoefficient α β (cylinderAntipodalDiffeomorph x) * -(α b) =
    cylinderFormCoefficient α β x * α b at h
  apply mul_right_cancel₀ hb
  calc
    cylinderFormCoefficient α β (cylinderAntipodalDiffeomorph x) * α b =
        -(cylinderFormCoefficient α β (cylinderAntipodalDiffeomorph x) * -(α b)) := by ring
    _ = -(cylinderFormCoefficient α β x * α b) := congrArg Neg.neg h
    _ = -cylinderFormCoefficient α β x * α b := by ring

private theorem not_exists_cylinder_antipodal_invariant_nonvanishing_top_form :
    ¬ ∃ β : DifferentialForm ((𝓡 2).prod 𝓘(Real, Real))
        (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) 3,
      (∀ x, β x ≠ 0) ∧
        ∀ (x : Cylinder) (v : Fin 3 → TangentSpace CylinderModel x),
          β (cylinderAntipodalDiffeomorph x)
            (fun i => mfderiv CylinderModel CylinderModel cylinderAntipodalDiffeomorph x (v i)) =
              β x v := by
  rintro ⟨β, hβ, hinv⟩
  obtain ⟨α, hα⟩ := exists_nonzero_alternating_three
  let _ : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1)
  let x : Cylinder := (⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩, 0)
  exact ne_neg_of_continuous_ne_zero (cylinderFormCoefficient_continuous α β)
    (cylinderFormCoefficient_ne_zero α hα β hβ) x (cylinderAntipodalDiffeomorph x)
      (cylinderFormCoefficient_antipodal α hα β hinv x)


theorem not_exists_nonvanishing_cylinderAntipodalQuotient_top_form :
    ¬ ∃ β : DifferentialForm ((𝓡 2).prod 𝓘(Real, Real)) CylinderAntipodalQuotient 3,
      ∀ x, β x ≠ 0 := by
  rintro ⟨β, hβ⟩
  let q := cylinderAntipodalQuotientMap
  have hq := cylinderAntipodalQuotientMap_isLocalDiffeomorph
  let η := DifferentialForm.pullback q hq.contMDiff β
  apply not_exists_cylinder_antipodal_invariant_nonvanishing_top_form
  refine ⟨η, ?_, ?_⟩
  · intro x
    exact DifferentialForm.pullback_ne_zero β q hq.contMDiff x (hβ _)
      (hq.mfderivToContinuousLinearEquiv (by simp) x).surjective
  · intro x v
    have hcomp : q ∘ (cylinderAntipodalDiffeomorph : Cylinder → Cylinder) = q := by
      funext y
      exact cylinderAntipodalQuotientMap_eq_iff.mpr (Or.inr rfl)
    have hp := DifferentialForm.pullback_comp
      (cylinderAntipodalDiffeomorph : Cylinder → Cylinder) cylinderAntipodalDiffeomorph.contMDiff
      q hq.contMDiff β
    have heq : DifferentialForm.pullback
        (cylinderAntipodalDiffeomorph : Cylinder → Cylinder) cylinderAntipodalDiffeomorph.contMDiff η = η := by
      simpa only [hcomp] using hp.symm
    have hv := congrArg (fun η : DifferentialForm CylinderModel Cylinder 3 => η x v) heq
    exact hv

theorem not_exists_nonvanishing_realProjectivePlane_prod_real_top_form :
    ¬ ∃ β : DifferentialForm ((𝓡 2).prod 𝓘(Real, Real)) (RealProjectivePlane × Real) 3,
      ∀ x, β x ≠ 0 := by
  rintro ⟨β, hβ⟩
  apply not_exists_nonvanishing_cylinderAntipodalQuotient_top_form
  refine ⟨DifferentialForm.pullback cylinderAntipodalQuotientDiffeomorph
    cylinderAntipodalQuotientDiffeomorph.contMDiff β, ?_⟩
  intro x
  exact DifferentialForm.pullback_ne_zero β cylinderAntipodalQuotientDiffeomorph
    cylinderAntipodalQuotientDiffeomorph.contMDiff x (hβ _)
      (cylinderAntipodalQuotientDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).surjective


set_option backward.isDefEq.respectTransparency false in
theorem exists_cylinderDiagonalQuotient_top_form
    (α : EuclideanSpace Real (Fin 3) [⋀^Fin 3]→L[Real] Real) (hα : α ≠ 0) :
    ∃ Ω : DifferentialForm ((𝓡 2).prod 𝓘(Real, Real)) CylinderDiagonalQuotient 3,
      (∀ x, Ω x ≠ 0) ∧ DifferentialForm.pullback cylinderDiagonalQuotientMap
        cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff Ω = cylinderDifferentialForm α := by
  let β := cylinderDifferentialForm (n := 2) α
  let q := cylinderDiagonalQuotientMap
  have hq := cylinderDiagonalQuotientMap_isLocalDiffeomorph
  have hs := cylinderDiagonalQuotientMap_surjective
  have hβ : ∀ x y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real,
      ∀ h : cylinderDiagonalQuotientMap x = cylinderDiagonalQuotientMap y,
        h ▸ (β x).compContinuousLinearMap
          (hq.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap =
        (β y).compContinuousLinearMap
          (hq.mfderivToContinuousLinearEquiv (by simp) y).symm.toContinuousLinearMap := by
    intro x y hxy
    rcases cylinderDiagonalQuotientMap_eq_iff.mp hxy with h | h
    · subst x
      cases hxy
      rfl
    · subst x
      have hcomp : q ∘ (cylinderDiagonalDiffeomorph : _ → _) = q := by
        funext z
        exact cylinderDiagonalQuotientMap_eq_iff.mpr (Or.inr rfl)
      exact DifferentialForm.comp_inverse_mfderiv_eq_of_fiber_preserving β hq
        cylinderDiagonalDiffeomorph hcomp (cylinderDifferentialForm_diagonal α) y
  refine ⟨DifferentialForm.descend β hq hs hβ, ?_, ?_⟩
  · exact DifferentialForm.descend_ne_zero β hq hs hβ (cylinderDifferentialForm_ne_zero α hα)
  · exact DifferentialForm.descend_pullback β hq hs hβ

set_option backward.isDefEq.respectTransparency false in
theorem exists_nonvanishing_cylinderDiagonalQuotient_top_form :
    ∃ Ω : DifferentialForm ((𝓡 2).prod 𝓘(Real, Real)) CylinderDiagonalQuotient 3,
      ∀ x, Ω x ≠ 0 := by
  obtain ⟨α, hα⟩ := exists_nonzero_alternating_three
  obtain ⟨Ω, hΩ, _⟩ := exists_cylinderDiagonalQuotient_top_form α hα
  exact ⟨Ω, hΩ⟩


theorem exists_nonvanishing_puncturedRealProjectiveThreeSpace_top_form :
    ∃ Ω : DifferentialForm (𝓡 3) PuncturedRealProjectiveThreeSpace 3,
      ∀ x, Ω x ≠ 0 := by
  obtain ⟨Ω, hΩ⟩ := exists_nonvanishing_cylinderDiagonalQuotient_top_form
  let e := cylinderDiagonalQuotientDiffeomorph.symm
  refine ⟨DifferentialForm.pullback e e.contMDiff Ω, fun x => ?_⟩
  exact DifferentialForm.pullback_ne_zero Ω e e.contMDiff x (hΩ (e x))
    (e.mfderivToContinuousLinearEquiv (by simp) x).surjective


end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/CylinderOrientation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/ModelCoverCylinderClassification.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
  [FiniteDimensional Real F] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners Real F H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [SigmaCompactSpace N] [T2Space N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace Real G]
  [FiniteDimensional Real G] {H'' : Type*} [TopologicalSpace H'']
  {K : ModelWithCorners Real G H''} [K.Boundaryless]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H'' Q]
  [IsManifold K ∞ Q] [SigmaCompactSpace Q] [T2Space Q]

private theorem solitonModelCovering_factorization_preserves_metric_potential
    {h : SmoothRiemannianMetric J N} {Fpot : C^∞⟮J, N; Real⟯}
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {k : SmoothRiemannianMetric K Q} {psi : C^∞⟮K, Q; Real⟯}
    {p : N → M} {q : N → Q}
    (hp : solitonModelCovering h Fpot g f p)
    (hq : solitonModelCovering h Fpot k psi q)
    (e : Q ≃ₘ⟮K, I⟯ M) (he : ∀ x, e (q x) = p x) :
    Diffeomorph.pullbackMetricCross g e = k ∧ ∀ y, f (e y) = psi y := by
  constructor
  · have hqld := solitonModelCovering_isLocalDiffeomorph hq
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    obtain ⟨x, rfl⟩ := solitonModelCovering_surjective hq y
    let D := hqld.mfderivToContinuousLinearEquiv (by simp) x
    have hD (u : TangentSpace K (q x)) : mfderiv J K q x (D.symm u) = u := by
      rw [← hqld.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact D.apply_symm_apply u
    have hcomp : (e : Q → M) ∘ q = p := funext he
    have hderiv : mfderiv K I e (q x) ∘L mfderiv J K q x = mfderiv J I p x := by
      have hd := mfderiv_comp x
        (e.contMDiff.mdifferentiableAt (by simp))
        (hqld.contMDiff.mdifferentiableAt (by simp))
      rw [hcomp] at hd
      exact hd.symm
    have heD (u : TangentSpace K (q x)) :
        mfderiv K I e (q x) u = mfderiv J I p x (D.symm u) := by
      have hd := congrArg (fun L => L (D.symm u)) hderiv
      change mfderiv K I e (q x) (mfderiv J K q x (D.symm u)) =
        mfderiv J I p x (D.symm u) at hd
      erw [hD] at hd
      exact hd
    rw [Diffeomorph.pullbackMetricCross_inner, heD, heD, he x]
    rw [← solitonModelCovering_metric hp]
    rw [solitonModelCovering_metric hq, hD, hD]
  · intro y
    obtain ⟨x, rfl⟩ := solitonModelCovering_surjective hq y
    rw [he x, ← solitonModelCovering_potential hp, solitonModelCovering_potential hq]

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {G : Type*} [TopologicalSpace G]
variable {J : ModelWithCorners Real E G} [J.Boundaryless]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [SigmaCompactSpace N] [T2Space N]

theorem solitonModelCovering_roundThreeCylinder_target_diffeomorph_trichotomy
    {g : SmoothRiemannianMetric J N} {f : C^∞⟮J, N; Real⟯}
    {cover : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → N}
    (hπ : solitonModelCovering roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerPotential g f cover) :
    (coveringDeckGroup cover = ⊥ ∧
      ∃ e : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ≃ₘ⟮
          (𝓡 2).prod 𝓘(Real, Real), J⟯ N,
        ∀ x, e x = cover x) ∨
    (coveringDeckGroup cover = cylinderAntipodalGroup ∧
      ∃ e : (RealProjectivePlane × Real) ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), J⟯ N,
        ∀ x, e (realProjectivePlaneQuotientMap x.1, x.2) = cover x) ∨
    (coveringDeckGroup cover = cylinderDiagonalGroup ∧
      ∃ e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮𝓡 3, J⟯ N,
        ∀ x, e (cylinderDiagonalQuotientDiffeomorph
          (cylinderDiagonalQuotientMap x)) = cover x) := by
  have hquotient := solitonModelCovering_roundThreeCylinder_isQuotientCoveringMap hπ
  have hlocal := solitonModelCovering_isLocalDiffeomorph hπ
  rcases solitonModelCovering_roundThreeCylinder_deckGroup_eq_trichotomy hπ with
    htrivial | hantipodal | hdiagonal
  · left
    have hinjective : Function.Injective cover := by
      intro x y hxy
      obtain ⟨gamma, hgamma⟩ := hquotient.apply_eq_iff_mem_orbit.mp hxy
      have hmem : gamma.1 ∈ (⊥ : Subgroup
          (Equiv.Perm
            (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real))) := by
        rw [← htrivial.1]
        exact gamma.property
      have hone : gamma.1 = 1 := by
        simpa only [Subgroup.mem_bot] using hmem
      change gamma.1 y = x at hgamma
      rw [hone] at hgamma
      exact hgamma.symm
    let e : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ≃ₘ⟮
        (𝓡 2).prod 𝓘(Real, Real), J⟯ N :=
      hlocal.diffeomorphOfBijective
        ⟨hinjective, solitonModelCovering_surjective hπ⟩
    exact ⟨htrivial.1, e, fun _ => rfl⟩
  · right
    left
    have hquotient' : IsQuotientCoveringMap cover cylinderAntipodalGroup :=
      (IsQuotientCoveringMap.subgroup_congr
        cover (Equiv.Perm
          (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real))
        (coveringDeckGroup cover) cylinderAntipodalGroup
        hantipodal.1).mp hquotient
    let e : (RealProjectivePlane × Real) ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), J⟯ N :=
      cylinderAntipodalQuotientDiffeomorph.symm.trans
        (hquotient'.orbitRelQuotientDiffeomorph hlocal)
    refine ⟨hantipodal.1, e, fun x => ?_⟩
    change (hquotient'.orbitRelQuotientDiffeomorph hlocal)
      (cylinderAntipodalQuotientDiffeomorph.symm
        (realProjectivePlaneQuotientMap x.1, x.2)) = cover x
    rw [cylinderAntipodalQuotientDiffeomorph_symm_apply]
    exact hquotient'.orbitRelQuotientDiffeomorph_apply hlocal x
  · right
    right
    have hquotient' : IsQuotientCoveringMap cover cylinderDiagonalGroup :=
      (IsQuotientCoveringMap.subgroup_congr
        cover (Equiv.Perm
          (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real))
        (coveringDeckGroup cover) cylinderDiagonalGroup
        hdiagonal.1).mp hquotient
    let e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮𝓡 3, J⟯ N :=
      cylinderDiagonalQuotientDiffeomorph.symm.trans
        (hquotient'.orbitRelQuotientDiffeomorph hlocal)
    refine ⟨hdiagonal.1, e, fun x => ?_⟩
    change (hquotient'.orbitRelQuotientDiffeomorph hlocal)
      (cylinderDiagonalQuotientDiffeomorph.symm
        (cylinderDiagonalQuotientDiffeomorph
          (cylinderDiagonalQuotientMap x))) = cover x
    rw [Diffeomorph.symm_apply_apply]
    exact hquotient'.orbitRelQuotientDiffeomorph_apply hlocal x

private instance euclideanThreeFinrankFact :
    Fact (Module.finrank Real (EuclideanSpace Real (Fin 3)) = 2 + 1) := ⟨by simp⟩

theorem solitonModelCovering_roundThreeCylinder_target_isometry_trichotomy
    {g : SmoothRiemannianMetric J N} {f : C^∞⟮J, N; Real⟯}
    {cover : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → N}
    (hπ : solitonModelCovering roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerPotential g f cover) :
    (coveringDeckGroup cover = ⊥ ∧
      ∃ e : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ≃ₘ⟮
          (𝓡 2).prod 𝓘(Real, Real), J⟯ N,
        (∀ x, e x = cover x) ∧
        Diffeomorph.pullbackMetricCross g e = roundThreeCylinderShrinkerMetric ∧
        ∀ x, f (e x) = 1 + x.2 ^ 2 / 4) ∨
    (coveringDeckGroup cover = cylinderAntipodalGroup ∧
      ∃ e : (RealProjectivePlane × Real) ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), J⟯ N,
        (∀ x, e (realProjectivePlaneQuotientMap x.1, x.2) = cover x) ∧
        Diffeomorph.pullbackMetricCross g e =
          (scaleMetric 2 (by norm_num)
            (roundProjectiveMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))).prod
              (euclideanMetric (E := Real)) ∧
        ∀ x, f (e x) = 1 + x.2 ^ 2 / 4) ∨
    (coveringDeckGroup cover = cylinderDiagonalGroup ∧
      ∃ e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮𝓡 3, J⟯ N,
        (∀ x, e (cylinderDiagonalQuotientDiffeomorph
          (cylinderDiagonalQuotientMap x)) = cover x) ∧
        Diffeomorph.pullbackMetricCross g
          (cylinderDiagonalQuotientDiffeomorph.trans e) = cylinderDiagonalQuotientMetric ∧
        ∀ x, f (e (cylinderDiagonalQuotientDiffeomorph x)) =
          cylinderDiagonalQuotientPotential x) := by
  rcases solitonModelCovering_roundThreeCylinder_target_diffeomorph_trichotomy hπ with
    ⟨hgroup, e, he⟩ | ⟨hgroup, e, he⟩ | ⟨hgroup, e, he⟩
  · left
    have hpres := solitonModelCovering_factorization_preserves_metric_potential hπ
      (solitonModelCovering_refl normalizedGradientRicciSoliton_roundThreeCylinder) e he
    exact ⟨hgroup, e, he, hpres.1, fun x =>
      (hpres.2 x).trans (roundThreeCylinderShrinkerPotential_apply x)⟩
  · right
    left
    let d := cylinderAntipodalQuotientDiffeomorph.trans e
    have hd : ∀ x, d (cylinderAntipodalQuotientMap x) = cover x := he
    have hpres := solitonModelCovering_factorization_preserves_metric_potential hπ
      solitonModelCovering_cylinderAntipodalQuotient d hd
    refine ⟨hgroup, e, he, ?_, ?_⟩
    · have hleft : Diffeomorph.pullbackMetricCross
          (Diffeomorph.pullbackMetricCross g e) cylinderAntipodalQuotientDiffeomorph =
            cylinderAntipodalQuotientMetric := by
        rw [Diffeomorph.pullbackMetricCross_trans]
        exact hpres.1
      exact (Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hleft).symm.trans
        (Diffeomorph.pullbackMetricCross_symm_eq_iff.mp
          cylinderAntipodalQuotientDiffeomorph_pullbackMetric)
    · intro x
      have hf := hpres.2 (cylinderAntipodalQuotientDiffeomorph.symm x)
      change f (e (cylinderAntipodalQuotientDiffeomorph
        (cylinderAntipodalQuotientDiffeomorph.symm x))) = _ at hf
      rw [Diffeomorph.apply_symm_apply] at hf
      exact hf.trans (cylinderAntipodalQuotientDiffeomorph_potential x)
  · right
    right
    let d := cylinderDiagonalQuotientDiffeomorph.trans e
    have hd : ∀ x, d (cylinderDiagonalQuotientMap x) = cover x := he
    have hpres := solitonModelCovering_factorization_preserves_metric_potential hπ
      solitonModelCovering_cylinderDiagonalQuotient d hd
    exact ⟨hgroup, e, he, hpres⟩


theorem solitonModelCovering_roundThreeCylinder_target_isometry_dichotomy_of_exists_nonvanishing_top_form
    {g : SmoothRiemannianMetric J N} {f : C^∞⟮J, N; Real⟯}
    {cover : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → N}
    (hπ : solitonModelCovering roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerPotential g f cover)
    (hΩ : ∃ Ω : DifferentialForm J N 3, ∀ x, Ω x ≠ 0) :
    (coveringDeckGroup cover = ⊥ ∧
      ∃ e : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ≃ₘ⟮
          (𝓡 2).prod 𝓘(Real, Real), J⟯ N,
        (∀ x, e x = cover x) ∧
        Diffeomorph.pullbackMetricCross g e = roundThreeCylinderShrinkerMetric ∧
        ∀ x, f (e x) = 1 + x.2 ^ 2 / 4) ∨
    (coveringDeckGroup cover = cylinderDiagonalGroup ∧
      ∃ e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮𝓡 3, J⟯ N,
        (∀ x, e (cylinderDiagonalQuotientDiffeomorph
          (cylinderDiagonalQuotientMap x)) = cover x) ∧
        Diffeomorph.pullbackMetricCross g
          (cylinderDiagonalQuotientDiffeomorph.trans e) = cylinderDiagonalQuotientMetric ∧
        ∀ x, f (e (cylinderDiagonalQuotientDiffeomorph x)) =
          cylinderDiagonalQuotientPotential x) := by
  rcases solitonModelCovering_roundThreeCylinder_target_isometry_trichotomy hπ with
    htrivial | hantipodal | hdiagonal
  · exact Or.inl htrivial
  · exfalso
    rcases hΩ with ⟨Ω, hΩ⟩
    have hpull : ∃ β : DifferentialForm ((𝓡 2).prod 𝓘(Real, Real))
        (RealProjectivePlane × Real) 3, ∀ x, β x ≠ 0 := by
      refine ⟨DifferentialForm.pullback hantipodal.2.choose
        hantipodal.2.choose.contMDiff Ω, ?_⟩
      intro x
      exact DifferentialForm.pullback_ne_zero Ω hantipodal.2.choose
        hantipodal.2.choose.contMDiff x (hΩ _)
          (hantipodal.2.choose.mfderivToContinuousLinearEquiv (by simp) x).surjective
    exact not_exists_nonvanishing_realProjectivePlane_prod_real_top_form hpull
  · exact Or.inr hdiagonal

section Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

private theorem cylinder_exists_nonvanishing_top_form :
    ∃ Ω : DifferentialForm ((𝓡 2).prod 𝓘(Real, Real))
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) 3, ∀ x, Ω x ≠ 0 := by
  obtain ⟨Ω, hΩ⟩ := exists_nonvanishing_cylinderDiagonalQuotient_top_form
  refine ⟨DifferentialForm.pullback cylinderDiagonalQuotientMap
    cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff Ω, fun x => ?_⟩
  exact DifferentialForm.pullback_ne_zero Ω cylinderDiagonalQuotientMap
    cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff x (hΩ _)
    (cylinderDiagonalQuotientMap_isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).surjective


theorem solitonModelCovering_roundThreeCylinder_exists_nonvanishing_top_form_iff
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {cover : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → M}
    (hcover : solitonModelCovering roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerPotential g f cover) :
    (∃ Ω : DifferentialForm I M 3, ∀ x, Ω x ≠ 0) ↔
      coveringDeckGroup cover ≠ cylinderAntipodalGroup := by
  rcases solitonModelCovering_roundThreeCylinder_target_diffeomorph_trichotomy hcover with
    ⟨hgroup, e, _⟩ | ⟨hgroup, e, _⟩ | ⟨hgroup, e, _⟩
  · have horient := (e.exists_nonvanishing_differentialForm_iff 3).mp
      cylinder_exists_nonvanishing_top_form
    exact iff_of_true horient (hgroup ▸ cylinderAntipodalGroup_ne_bot.symm)
  · have hnon : ¬ ∃ Ω : DifferentialForm I M 3, ∀ x, Ω x ≠ 0 := by
      intro hΩ
      exact not_exists_nonvanishing_realProjectivePlane_prod_real_top_form
        ((e.exists_nonvanishing_differentialForm_iff 3).mpr hΩ)
    exact iff_of_false hnon (by rw [hgroup]; simp)
  · have horient := (e.exists_nonvanishing_differentialForm_iff 3).mp
      exists_nonvanishing_puncturedRealProjectiveThreeSpace_top_form
    exact iff_of_true horient (hgroup ▸ cylinderAntipodalGroup_ne_cylinderDiagonalGroup.symm)


end Orientation

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/ModelCoverCylinderClassification.lean ======
