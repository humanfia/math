-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/LocalHomeomorph/Univalent.lean, DifferentialGeometry/Analysis/Calculus/Inverse/Univalent.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Submission.DG.Analysis.Calculus.Inverse.LocalInverse

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/LocalHomeomorph/Univalent.lean ======
section


section

noncomputable section
open Set Filter Topology
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem IsLocalHomeomorphOn.isOpenEmbedding_restrict_of_injOn
    {f : X → Y} {Ω : Set X} (hf : IsLocalHomeomorphOn f Ω)
    (hΩ : IsOpen Ω) (hi : InjOn f Ω) : IsOpenEmbedding (Ω.domRestrict f) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.mp hf.continuousOn)
    (fun x y hxy => Subtype.ext (hi x.property y.property hxy))
  apply isOpenMap_iff_nhds_le.mpr
  intro x
  have he : Filter.map (Ω.domRestrict f) (𝓝 x) = 𝓝 (f x) := by
    change Filter.map (f ∘ Subtype.val) (𝓝 x) = _
    rw [← Filter.map_map, hΩ.isOpenEmbedding_subtypeVal.map_nhds_eq, hf.map_nhds_eq x.property]
  exact he.ge

theorem IsLocalHomeomorphOn.exists_openPartialHomeomorph_of_injOn [Nonempty X]
    {f : X → Y} {Ω : Set X} (hf : IsLocalHomeomorphOn f Ω)
    (hΩ : IsOpen Ω) (hi : InjOn f Ω) :
    ∃ e : OpenPartialHomeomorph X Y, e.source = Ω ∧ e.target = f '' Ω ∧ (e : X → Y) = f := by
  let e := hi.toPartialEquiv f Ω
  let E := OpenPartialHomeomorph.ofContinuousOpenRestrict e hf.continuousOn
    (hf.isOpenEmbedding_restrict_of_injOn hΩ hi).isOpenMap hΩ
  exact ⟨E, rfl, rfl, rfl⟩

end

end
end
-- ====== end DifferentialGeometry/Topology/LocalHomeomorph/Univalent.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/Inverse/Univalent.lean ======
section


section

noncomputable section
open Set Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_smooth_openPartialHomeomorph_of_injOn_det_ne_zero
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → E} (hf : ContDiffOn ℝ ∞ f Ω)
    (hi : InjOn f Ω) (hd : ∀ z ∈ Ω, (fderiv ℝ f z).toLinearMap.det ≠ 0) :
    ∃ e : OpenPartialHomeomorph E E, e.source = Ω ∧ e.target = f '' Ω ∧
      (e : E → E) = f ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hlocal : IsLocalHomeomorphOn f Ω := by
    intro z hz
    let K := ((fderiv ℝ f z).toLinearMap.equivOfIsUnitDet
      (isUnit_iff_ne_zero.mpr (hd z hz))).toContinuousLinearEquiv
    have hK : K.toContinuousLinearMap = fderiv ℝ f z := by
      ext v
      exact LinearMap.equivOfIsUnitDet_apply _ v
    have hdf : HasFDerivAt f K.toContinuousLinearMap z := by
      rw [hK]
      exact ((hf.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hz)).hasFDerivAt
    obtain ⟨e, hez, _, _, _, heq⟩ := exists_localInverse_of_hasFDerivAt_equiv hf hΩ hz hdf
    exact ⟨e, hez, (funext heq).symm⟩
  obtain ⟨e, hes, het, hef⟩ := hlocal.exists_openPartialHomeomorph_of_injOn hΩ hi
  have he : ContDiffOn ℝ ∞ e e.source := by simpa only [hef, hes] using hf
  refine ⟨e, hes, het, hef, he, ?_⟩
  intro z hz
  have hx := e.map_target hz
  have hdx : (fderiv ℝ e (e.symm z)).toLinearMap.det ≠ 0 := by
    rw [hef]
    exact hd _ (hes ▸ hx)
  let K := ((fderiv ℝ e (e.symm z)).toLinearMap.equivOfIsUnitDet
    (isUnit_iff_ne_zero.mpr hdx)).toContinuousLinearEquiv
  have hK : K.toContinuousLinearMap = fderiv ℝ e (e.symm z) := by
    ext v
    exact LinearMap.equivOfIsUnitDet_apply _ v
  have hec := he.contDiffAt (e.open_source.mem_nhds hx)
  have hdf : HasFDerivAt e K.toContinuousLinearMap (e.symm z) := by
    rw [hK]
    exact (hec.differentiableAt (by simp)).hasFDerivAt
  exact (e.contDiffAt_symm hz hdf hec).contDiffWithinAt

end DifferentialGeometry.Analysis

end

end

section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem exists_open_det_fderiv_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x : E} {s : Set E}
    (hf : ContDiffAt ℝ 1 f x) (hs : s ∈ 𝓝 x)
    (hpos : 0 < (fderiv ℝ f x).det) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ s ∧
      ∀ y ∈ U, 0 < (fderiv ℝ f y).det := by
  have hc : ContinuousAt (fun y => (fderiv ℝ f y).det) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (hf.continuousAt_fderiv one_ne_zero)
  have hp : {y : E | 0 < (fderiv ℝ f y).det} ∈ 𝓝 x :=
    hc.preimage_mem_nhds (Ioi_mem_nhds hpos)
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp (inter_mem hs hp)
  exact ⟨U, hUopen, hxU, fun y hy => (hUsub hy).1,
    fun y hy => (hUsub hy).2⟩

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Inverse/Univalent.lean ======
