-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/InteriorCoordinates.lean, DifferentialGeometry/Topology/Manifold/SmoothOpenCover.lean, DifferentialGeometry/Topology/Manifold/GluingAtlas.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Submission.DG.Topology.Manifold.OpenCoverAtlas
import Mathlib.Topology.Gluing
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Submission.DG.Topology.Attachment.TransitionGluing

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/InteriorCoordinates.lean ======
section


noncomputable section
open Set Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

theorem exists_interior_coordinates {x : M} (hx : I.IsInteriorPoint x) :
    ∃ d : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞,
      x ∈ d.source ∧ d.source ⊆ I.interior M ∧
      (d : M → E) = extChartAt I x ∧ (d.symm : E → M) = (extChartAt I x).symm := by
  let p := extChartAt I x
  let S := p.source ∩ p ⁻¹' interior p.target
  have hS : IsOpen S := (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) isOpen_interior
  let e : PartialEquiv M E :=
    { toFun := p
      invFun := p.symm
      source := S
      target := interior p.target
      map_source' := fun _ hy ↦ hy.2
      map_target' := fun y hy ↦ ⟨p.map_target (interior_subset hy), by
        change p (p.symm y) ∈ interior p.target
        rwa [p.right_inv (interior_subset hy)]⟩
      left_inv' := fun _ hy ↦ p.left_inv hy.1
      right_inv' := fun _ hy ↦ p.right_inv (interior_subset hy) }
  let d : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ :=
    { toPartialEquiv := e
      open_source := hS
      open_target := isOpen_interior
      contMDiffOn_toFun := (contMDiffOn_extChartAt (I := I) (x := x)).mono
        (fun y hy ↦ by simpa only [p, extChartAt_source] using hy.1)
      contMDiffOn_invFun := (contMDiffOn_extChartAt_symm x).mono interior_subset }
  refine ⟨d, ⟨mem_extChartAt_source x, I.isInteriorPoint_iff.mp hx⟩, ?_, rfl, rfl⟩
  intro y hy
  exact (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x)
    (show y ∈ (chartAt H x).source by simpa only [p, extChartAt_source] using hy.1)).2 hy.2

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/InteriorCoordinates.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SmoothOpenCover.lean ======
section


noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {ι E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Q]
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {H : ι → Type*} [∀ i, TopologicalSpace (H i)]
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)]
  {I : ∀ i, ModelWithCorners ℝ (F i) (H i)} [∀ i, IsManifold (I i) ∞ (M i)]

set_option backward.isDefEq.respectTransparency false in
theorem exists_smoothAtlas_of_openCover
    (e : ∀ i, OpenPartialHomeomorph (M i) Q)
    (hcover : ∀ q : Q, ∃ i, q ∈ (e i).target)
    (hinterior : ∀ i, (e i).source ⊆ (I i).interior (M i))
    (L : ∀ i, F i ≃L[ℝ] E)
    (hcompat : ∀ i j, ContMDiffOn (I i) (I j) ∞
      ((e i).trans (e j).symm) ((e i).trans (e j).symm).source) :
    ∃ C : ChartedSpace E Q, letI := C
      IsManifold 𝓘(ℝ, E) ∞ Q ∧ ∀ i,
        ContMDiffOn (I i) 𝓘(ℝ, E) ∞ (e i) (e i).source ∧
        ContMDiffOn 𝓘(ℝ, E) (I i) ∞ (e i).symm (e i).target := by
  classical
  let A := Σ i, (e i).source
  have hcoord (v : A) : ∃ d : PartialDiffeomorph (I v.1) 𝓘(ℝ, E) (M v.1) E ∞,
      v.2.1 ∈ d.source := by
    obtain ⟨p, hp, _, _, _⟩ := exists_interior_coordinates (hinterior v.1 v.2.2)
    let d := p.trans (L v.1).toDiffeomorph.toPartialDiffeomorph
    exact ⟨d, hp, mem_univ _⟩
  let p (v : A) := (hcoord v).choose
  have hp (v : A) : v.2.1 ∈ (p v).source := (hcoord v).choose_spec
  let c (v : A) := (e v.1).symm.trans (p v).toOpenPartialHomeomorph
  have hc : ∀ q : Q, ∃ v, q ∈ (c v).source := by
    intro q
    obtain ⟨i, hq⟩ := hcover q
    let v : A := ⟨i, (e i).symm q, (e i).map_target hq⟩
    exact ⟨v, hq, hp v⟩
  let C := chartedSpaceOfOpenCover c hc
  have hman : IsManifold 𝓘(ℝ, E) ∞ Q := by
    apply isManifold_chartedSpaceOfOpenCover c hc
    intro v w
    let t : PartialDiffeomorph (I v.1) (I w.1) (M v.1) (M w.1) ∞ :=
      { toPartialEquiv := ((e v.1).trans (e w.1).symm).toPartialEquiv
        open_source := ((e v.1).trans (e w.1).symm).open_source
        open_target := ((e v.1).trans (e w.1).symm).open_target
        contMDiffOn_toFun := hcompat v.1 w.1
        contMDiffOn_invFun := hcompat w.1 v.1 }
    have hh := (((p v).symm.trans t).trans (p w)).contMDiffOn.contDiffOn
    change ContDiffOn ℝ ∞
      (((p v).toOpenPartialHomeomorph.symm.trans ((e v.1).trans (e w.1).symm)).trans
        (p w).toOpenPartialHomeomorph)
      (((p v).toOpenPartialHomeomorph.symm.trans ((e v.1).trans (e w.1).symm)).trans
        (p w).toOpenPartialHomeomorph).source at hh
    simpa only [c, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_assoc] using hh
  let := hman
  have hmem (v : A) : c v ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q :=
    IsManifold.subset_maximalAtlas ⟨v, rfl⟩
  refine ⟨C, hman, ?_⟩
  intro i
  constructor
  · intro x hx
    let v : A := ⟨i, x, hx⟩
    have hcx : e i x ∈ (c v).source := by
      refine ⟨(e i).map_source hx, ?_⟩
      change (e i).symm (e i x) ∈ (p v).source
      rw [(e i).left_inv hx]
      exact hp v
    have hct : p v x ∈ (c v).target := by
      have hh := (c v).map_source hcx
      change p v ((e i).symm (e i x)) ∈ (c v).target at hh
      rwa [(e i).left_inv hx] at hh
    have hs := (contMDiffAt_symm_of_mem_maximalAtlas (hmem v) hct).comp x
      ((p v).contMDiffOn.contMDiffAt ((p v).open_source.mem_nhds (hp v)))
    apply (hs.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(p v).open_source.mem_nhds (hp v)] with y hy
    change e i y = e i ((p v).symm (p v y))
    exact congrArg (e i) ((p v).left_inv hy).symm
  · intro q hq
    let v : A := ⟨i, (e i).symm q, (e i).map_target hq⟩
    have hcs : q ∈ (c v).source := ⟨hq, hp v⟩
    have hpt : c v q ∈ (p v).target := (p v).map_source (hp v)
    have hs := ((p v).symm.contMDiffOn.contMDiffAt
      ((p v).open_target.mem_nhds hpt)).comp q
      (contMDiffAt_of_mem_maximalAtlas (hmem v) hcs)
    apply (hs.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(c v).open_source.mem_nhds hcs] with y hy
    change (e i).symm y = (p v).symm (p v ((e i).symm y))
    exact ((p v).left_inv hy.2).symm

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SmoothOpenCover.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/GluingAtlas.lean ======
section


section

set_option autoImplicit false

noncomputable section

namespace TopCat.GlueData

universe u
variable (D : TopCat.GlueData.{u})

theorem gluing_transition_source (i j : D.J)
    [Nonempty (D.U i)] [Nonempty (D.U j)] :
    let e := (D.ι_isOpenEmbedding i).toOpenPartialHomeomorph (D.toGlueData.ι i)
    let f := (D.ι_isOpenEmbedding j).toOpenPartialHomeomorph (D.toGlueData.ι j)
    (e.trans f.symm).source = Set.range (D.f i j) := by
  dsimp only
  rw [OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,
    Set.univ_inter,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  exact D.preimage_range j i

theorem gluing_transition_apply (i j : D.J)
    [Nonempty (D.U i)] [Nonempty (D.U j)] (x : D.V (i, j)) :
    let e := (D.ι_isOpenEmbedding i).toOpenPartialHomeomorph (D.toGlueData.ι i)
    let f := (D.ι_isOpenEmbedding j).toOpenPartialHomeomorph (D.toGlueData.ι j)
    (e.trans f.symm) (D.f i j x) = D.f j i (D.t i j x) := by
  dsimp only
  rw [OpenPartialHomeomorph.trans_apply,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply,
    ← D.glue_condition_apply i j x]
  exact (D.ι_isOpenEmbedding j).toOpenPartialHomeomorph_left_inv
    (D.toGlueData.ι j)

end TopCat.GlueData

end

end

section

noncomputable section
open scoped ContDiff
namespace TopCat.GlueData
open TopologicalSpace Topology
universe u
variable {ι E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Opens E) [Nonempty U] (near : ι → ι → Bool)
    (J : {a : ι × ι // near a.1 a.2 = true} → E → E)
    (hJ : ∀ a, ContinuousOn (J a) U)
    (hrefl : ∀ i, near i i = true)
    (hsymm : ∀ i j, near i j = true → near j i = true)
    (hself : ∀ i x, x ∈ U → J ⟨(i, i), hrefl i⟩ x = x)
    (hinv : ∀ i j (h : near i j = true) x, x ∈ U → J ⟨(i, j), h⟩ x ∈ U →
      J ⟨(j, i), hsymm i j h⟩ (J ⟨(i, j), h⟩ x) = x)
    (htrans : ∀ i j k (hij : near i j = true) (hjk : near j k = true) x,
      x ∈ U → J ⟨(i, j), hij⟩ x ∈ U → J ⟨(j, k), hjk⟩ (J ⟨(i, j), hij⟩ x) ∈ U →
      ∃ hik : near i k = true,
        J ⟨(i, k), hik⟩ x = J ⟨(j, k), hjk⟩ (J ⟨(i, j), hij⟩ x))

local notation "D" => ofTransitionMaps (U : Set E) U.isOpen near J hJ hrefl hsymm hself hinv htrans

private def gluingInclusion (i : ι) : OpenPartialHomeomorph U (D).toGlueData.glued :=
  ((D).ι_isOpenEmbedding i).toOpenPartialHomeomorph ((D).toGlueData.ι i)

omit [NormedSpace ℝ E] in
private theorem gluingInclusion_cover :
    ∀ q : (D).toGlueData.glued, ∃ i, q ∈
      (gluingInclusion U near J hJ hrefl hsymm hself hinv htrans i).target := by
  intro q
  obtain ⟨i, x, hx⟩ := (D).ι_jointly_surjective q
  exact ⟨i, ⟨x, Set.mem_univ _, hx⟩⟩

omit [Nonempty U] in
private theorem contMDiffOn_restrict_open {F : E → E}
    (hF : ContDiffOn ℝ ∞ F U) :
    ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ∞ (fun v : U => F v) := by
  intro v
  apply contMDiffAt_subtype_iff.mpr
  exact (hF.contDiffAt (U.isOpen.mem_nhds v.property)).contMDiffAt

private theorem gluingInclusion_transition_contMDiff
    (hsmooth : ∀ a, ContDiffOn ℝ ∞ (J a) U) (i j : ι) :
    ContMDiffOn (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ∞
      ((gluingInclusion U near J hJ hrefl hsymm hself hinv htrans i).trans
        (gluingInclusion U near J hJ hrefl hsymm hself hinv htrans j).symm)
      ((gluingInclusion U near J hJ hrefl hsymm hself hinv htrans i).trans
        (gluingInclusion U near J hJ hrefl hsymm hself hinv htrans j).symm).source := by
  intro x hx
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff U]
  let : Nonempty ((D).U i) := ⟨(Classical.choice (show Nonempty U from inferInstance))⟩
  let : Nonempty ((D).U j) := ⟨(Classical.choice (show Nonempty U from inferInstance))⟩
  have hsource := (D).gluing_transition_source i j
  change ((gluingInclusion U near J hJ hrefl hsymm hself hinv htrans i).trans
    (gluingInclusion U near J hJ hrefl hsymm hself hinv htrans j).symm).source =
      Set.range ((D).f i j) at hsource
  rw [hsource] at hx
  obtain ⟨z, rfl⟩ := hx
  change (transitionOverlap (U : Set E) U.isOpen near J hJ i j) at z
  let hij : near i j = true := z.property.choose
  have hcomp := contMDiffOn_restrict_open U (hsmooth ⟨(i, j), hij⟩)
    (show U from z.val)
  apply hcomp.contMDiffWithinAt.congr
  · intro y hy
    rw [hsource] at hy
    obtain ⟨w, rfl⟩ := hy
    have heq := (D).gluing_transition_apply i j w
    exact congrArg Subtype.val heq
  · exact congrArg Subtype.val ((D).gluing_transition_apply i j z)

theorem exists_smooth_atlas_ofTransitionMaps
    (hsmooth : ∀ a, ContDiffOn ℝ ∞ (J a) U) :
    ∃ C : ChartedSpace E (D).toGlueData.glued, letI := C
      IsManifold (modelWithCornersSelf ℝ E) ∞ (D).toGlueData.glued ∧
      ∀ i : ι, IsLocalDiffeomorph (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ∞
        (fun x : U => (D).toGlueData.ι i x) := by
  let e := gluingInclusion U near J hJ hrefl hsymm hself hinv htrans
  have hcover := gluingInclusion_cover U near J hJ hrefl hsymm hself hinv htrans
  have hinterior : ∀ i, (e i).source ⊆ (modelWithCornersSelf ℝ E).interior U := by
    intro i x hx
    exact BoundarylessManifold.isInteriorPoint
  have hcompat := gluingInclusion_transition_contMDiff U near J hJ hrefl hsymm hself hinv htrans hsmooth
  obtain ⟨C, hC, he⟩ := DifferentialGeometry.Topology.Manifold.exists_smoothAtlas_of_openCover
    e hcover hinterior (fun _ => ContinuousLinearEquiv.refl ℝ E) hcompat
  let := C
  let := hC
  refine ⟨C, hC, ?_⟩
  intro i x
  let p : PartialDiffeomorph (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E)
      U (D).toGlueData.glued ∞ :=
    { toPartialEquiv := (e i).toPartialEquiv
      open_source := (e i).open_source
      open_target := (e i).open_target
      contMDiffOn_toFun := (he i).1
      contMDiffOn_invFun := (he i).2 }
  exact ⟨p, Set.mem_univ x, fun _ _ => rfl⟩

end TopCat.GlueData

end

end
end
-- ====== end DifferentialGeometry/Topology/Manifold/GluingAtlas.lean ======
