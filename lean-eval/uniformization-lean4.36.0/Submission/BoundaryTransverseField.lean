import Submission.BoundaryLocalBicollar
import Submission.HalfPlaneConormal
import Submission.RiemannSurface
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

open LeanEval.Geometry
open scoped Manifold ContDiff Topology Bundle

namespace Submission

open Set
open Topology
open Bundle

noncomputable section

namespace AmbientRealC1OpenPartialHomeomorph

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The differentiability package corresponding to the two `C¹` fields of an ambient chart. -/
theorem mdifferentiable (e : AmbientRealC1OpenPartialHomeomorph X) :
    e.toOpenPartialHomeomorph.MDifferentiable
      (modelWithCornersSelf ℝ ℂ)
      (modelWithCornersSelf ℝ (ℝ × ℝ)) :=
  ⟨e.contMDiffOn_toFun.mdifferentiableOn one_ne_zero,
    e.contMDiffOn_invFun.mdifferentiableOn one_ne_zero⟩

end AmbientRealC1OpenPartialHomeomorph

namespace AmbientC1CompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

local instance realC1Manifold :
    IsManifold (modelWithCornersSelf ℝ ℂ) 1 X :=
  complex_c1_manifold_is_real_c1

local instance realAnalyticManifold :
    IsManifold (modelWithCornersSelf ℝ ℂ) (⊤ : WithTop ℕ∞) X :=
  complex_c1_manifold_is_real_smooth

local instance realSmoothManifold :
    IsManifold (modelWithCornersSelf ℝ ℂ) ∞ X :=
  IsManifold.of_le le_top

/-- The normal component of an ambient tangent vector in the selected boundary chart. -/
noncomputable def boundaryNormalComponent (K : AmbientC1CompactSurface X)
    (x : X) (hx : x ∈ frontier K.carrier)
    (v : TangentSpace (modelWithCornersSelf ℝ ℂ) x) : ℝ :=
  ((mfderiv (modelWithCornersSelf ℝ ℂ)
      (modelWithCornersSelf ℝ (ℝ × ℝ))
      (K.boundaryC1Chart ⟨x, hx⟩).toOpenPartialHomeomorph x) v).1

/-- The fiberwise open convex cone of inward-pointing vectors along the boundary, with no
constraint away from the boundary. -/
noncomputable def inwardTangentCone (K : AmbientC1CompactSurface X) (x : X) :
    Set (TangentSpace (modelWithCornersSelf ℝ ℂ) x) := by
  classical
  exact if hx : x ∈ frontier K.carrier then
      {v | 0 < K.boundaryNormalComponent x hx v}
    else univ

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
theorem convex_inwardTangentCone (K : AmbientC1CompactSurface X) (x : X) :
    Convex ℝ (K.inwardTangentCone x) := by
  classical
  by_cases hx : x ∈ frontier K.carrier
  · rw [inwardTangentCone, dif_pos hx]
    exact convex_halfSpace_gt
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (mfderiv (modelWithCornersSelf ℝ ℂ)
          (modelWithCornersSelf ℝ (ℝ × ℝ))
          (K.boundaryC1Chart ⟨x, hx⟩).toOpenPartialHomeomorph x)).isLinear 0
  · rw [inwardTangentCone, dif_neg hx]
    exact convex_univ

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
theorem boundaryChartTransition_contDiffOn
    (e f : AmbientRealC1OpenPartialHomeomorph X) :
    ContDiffOn ℝ 1
      (e.toOpenPartialHomeomorph.symm.trans f.toOpenPartialHomeomorph)
      (e.toOpenPartialHomeomorph.symm.trans f.toOpenPartialHomeomorph).source := by
  rw [← contMDiffOn_iff_contDiffOn]
  have he := e.contMDiffOn_invFun.mono
    (show (e.toOpenPartialHomeomorph.symm.trans
        f.toOpenPartialHomeomorph).source ⊆
        e.toOpenPartialHomeomorph.target by
      rw [OpenPartialHomeomorph.trans_source]
      exact inter_subset_left)
  have hf := f.contMDiffOn_toFun.comp
    (s := (e.toOpenPartialHomeomorph.symm.trans
      f.toOpenPartialHomeomorph).source)
    (t := f.toOpenPartialHomeomorph.source) he (by
      intro y hy
      rw [OpenPartialHomeomorph.trans_source] at hy
      exact hy.2)
  simpa only [OpenPartialHomeomorph.coe_trans] using hf

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
theorem boundaryChartTransition_symm_contDiffOn
    (e f : AmbientRealC1OpenPartialHomeomorph X) :
    ContDiffOn ℝ 1
      (e.toOpenPartialHomeomorph.symm.trans f.toOpenPartialHomeomorph).symm
      (e.toOpenPartialHomeomorph.symm.trans f.toOpenPartialHomeomorph).target := by
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
  exact boundaryChartTransition_contDiffOn f e

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
theorem boundaryChartTransition_isImage
    {K : AmbientC1CompactSurface X}
    (e f : AmbientRealC1OpenPartialHomeomorph X)
    (he : e.toOpenPartialHomeomorph.IsImage K.carrier
      ComplexCoordinateDisk.coordinateHalfPlane)
    (hf : f.toOpenPartialHomeomorph.IsImage K.carrier
      ComplexCoordinateDisk.coordinateHalfPlane) :
    (e.toOpenPartialHomeomorph.symm.trans f.toOpenPartialHomeomorph).IsImage
      ComplexCoordinateDisk.coordinateHalfPlane
      ComplexCoordinateDisk.coordinateHalfPlane := by
  intro y hy
  rw [OpenPartialHomeomorph.trans_source] at hy
  have hey : e.toOpenPartialHomeomorph.symm y ∈
      e.toOpenPartialHomeomorph.source :=
    e.toOpenPartialHomeomorph.mapsTo_symm hy.1
  have hleft := hf.apply_mem_iff hy.2
  have hright := he.symm_apply_mem_iff hy.1
  simpa only [OpenPartialHomeomorph.trans_apply] using hleft.trans hright

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
set_option backward.isDefEq.respectTransparency false in
/-- Positivity of the inward normal component is independent of the selected ambient boundary
chart.  Complex orientation fixes the choice of half-plane side, and the transition lemma rules
out a sign reversal. -/
theorem boundaryNormalComponent_pos_of_chart
    (K : AmbientC1CompactSurface X) {x : X}
    (hx : x ∈ frontier K.carrier)
    (e : AmbientRealC1OpenPartialHomeomorph X)
    (hxe : x ∈ e.toOpenPartialHomeomorph.source)
    (he : e.toOpenPartialHomeomorph.IsImage K.carrier
      ComplexCoordinateDisk.coordinateHalfPlane)
    (v : TangentSpace (modelWithCornersSelf ℝ ℂ) x)
    (hv : 0 < ((mfderiv (modelWithCornersSelf ℝ ℂ)
      (modelWithCornersSelf ℝ (ℝ × ℝ))
      e.toOpenPartialHomeomorph x) v).1) :
    0 < K.boundaryNormalComponent x hx v := by
  let f := K.boundaryC1Chart ⟨x, hx⟩
  let t := e.toOpenPartialHomeomorph.symm.trans f.toOpenPartialHomeomorph
  have hxf : x ∈ f.toOpenPartialHomeomorph.source :=
    K.mem_boundaryC1Chart_source ⟨x, hx⟩
  have htf : f.toOpenPartialHomeomorph.IsImage K.carrier
      ComplexCoordinateDisk.coordinateHalfPlane :=
    K.boundaryC1Chart_isImage ⟨x, hx⟩
  have hleft : e.toOpenPartialHomeomorph.symm
      (e.toOpenPartialHomeomorph x) = x :=
    e.toOpenPartialHomeomorph.left_inv hxe
  have hxf' : e.toOpenPartialHomeomorph.symm
      (e.toOpenPartialHomeomorph x) ∈
      f.toOpenPartialHomeomorph.source := by
    simpa only [hleft] using hxf
  have hzt : e.toOpenPartialHomeomorph x ∈ t.source := by
    change e.toOpenPartialHomeomorph x ∈ (e.toOpenPartialHomeomorph.symm.trans
      f.toOpenPartialHomeomorph).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨e.toOpenPartialHomeomorph.map_source hxe, ?_⟩
    exact hxf'
  have hzBoundary : e.toOpenPartialHomeomorph x ∈ coordinateBoundaryLine := by
    rw [← frontier_coordinateHalfPlane]
    exact (he.frontier.apply_mem_iff hxe).mpr hx
  have htpos :
      0 < ((fderiv ℝ t (e.toOpenPartialHomeomorph x))
        ((mfderiv (modelWithCornersSelf ℝ ℂ)
          (modelWithCornersSelf ℝ (ℝ × ℝ))
          e.toOpenPartialHomeomorph x) v)).1 := by
    apply HalfPlaneConormal.fderiv_apply_fst_pos t
      (boundaryChartTransition_contDiffOn e f)
      (boundaryChartTransition_symm_contDiffOn e f)
      (boundaryChartTransition_isImage e f he htf) hzt hzBoundary
    exact hv
  have heMD := e.mdifferentiable
  have hfMD := f.mdifferentiable
  have hinv :
      (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ))
          (modelWithCornersSelf ℝ ℂ) e.toOpenPartialHomeomorph.symm
          (e.toOpenPartialHomeomorph x))
          ((mfderiv (modelWithCornersSelf ℝ ℂ)
            (modelWithCornersSelf ℝ (ℝ × ℝ))
            e.toOpenPartialHomeomorph x) v) = v := by
    rw [hleft]
    change ((mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ))
      (modelWithCornersSelf ℝ ℂ) e.toOpenPartialHomeomorph.symm
        (e.toOpenPartialHomeomorph x)).comp
      (mfderiv (modelWithCornersSelf ℝ ℂ)
        (modelWithCornersSelf ℝ (ℝ × ℝ))
        e.toOpenPartialHomeomorph x)) v = v
    have h := congrArg (fun L => L v) (heMD.symm_comp_deriv hxe)
    rw [hleft] at h
    exact h
  have hcomp := mfderiv_comp_apply (e.toOpenPartialHomeomorph x)
    (hfMD.mdifferentiableAt hxf')
    (heMD.mdifferentiableAt_symm
      (e.toOpenPartialHomeomorph.map_source hxe))
    ((mfderiv (modelWithCornersSelf ℝ ℂ)
      (modelWithCornersSelf ℝ (ℝ × ℝ)) e.toOpenPartialHomeomorph x) v)
  have htEq :
      (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ))
          (modelWithCornersSelf ℝ (ℝ × ℝ)) t
          (e.toOpenPartialHomeomorph x))
          ((mfderiv (modelWithCornersSelf ℝ ℂ)
            (modelWithCornersSelf ℝ (ℝ × ℝ))
            e.toOpenPartialHomeomorph x) v) =
        (mfderiv (modelWithCornersSelf ℝ ℂ)
          (modelWithCornersSelf ℝ (ℝ × ℝ))
          f.toOpenPartialHomeomorph x) v := by
    rw [hleft] at hcomp
    change (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ))
      (modelWithCornersSelf ℝ (ℝ × ℝ))
      (f.toOpenPartialHomeomorph ∘ e.toOpenPartialHomeomorph.symm)
      (e.toOpenPartialHomeomorph x))
        ((mfderiv (modelWithCornersSelf ℝ ℂ)
          (modelWithCornersSelf ℝ (ℝ × ℝ))
          e.toOpenPartialHomeomorph x) v) = _
    calc
      _ = (mfderiv (modelWithCornersSelf ℝ ℂ)
          (modelWithCornersSelf ℝ (ℝ × ℝ))
          f.toOpenPartialHomeomorph x)
          ((mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ))
            (modelWithCornersSelf ℝ ℂ) e.toOpenPartialHomeomorph.symm
            (e.toOpenPartialHomeomorph x))
            ((mfderiv (modelWithCornersSelf ℝ ℂ)
              (modelWithCornersSelf ℝ (ℝ × ℝ))
              e.toOpenPartialHomeomorph x) v)) := hcomp
      _ = _ := congrArg
        (mfderiv (modelWithCornersSelf ℝ ℂ)
          (modelWithCornersSelf ℝ (ℝ × ℝ))
          f.toOpenPartialHomeomorph x) hinv
  change 0 < ((mfderiv (modelWithCornersSelf ℝ ℂ)
    (modelWithCornersSelf ℝ (ℝ × ℝ)) f.toOpenPartialHomeomorph x) v).1
  rw [← htEq]
  rw [mfderiv_eq_fderiv]
  exact htpos

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
set_option backward.isDefEq.respectTransparency false in
/-- Pull the standard inward coordinate vector back to the ambient tangent space. -/
noncomputable def chartInwardVector
    (e : AmbientRealC1OpenPartialHomeomorph X) {x : X}
    (hx : x ∈ e.toOpenPartialHomeomorph.source) :
    TangentSpace (modelWithCornersSelf ℝ ℂ) x :=
  (e.mdifferentiable.mfderiv hx).symm HalfPlaneConormal.inwardVector

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
set_option backward.isDefEq.respectTransparency false in
theorem mfderiv_chartInwardVector
    (e : AmbientRealC1OpenPartialHomeomorph X) {x : X}
    (hx : x ∈ e.toOpenPartialHomeomorph.source) :
    (mfderiv (modelWithCornersSelf ℝ ℂ)
      (modelWithCornersSelf ℝ (ℝ × ℝ))
      e.toOpenPartialHomeomorph x) (chartInwardVector e hx) =
        HalfPlaneConormal.inwardVector := by
  exact (e.mdifferentiable.mfderiv hx).apply_symm_apply
    HalfPlaneConormal.inwardVector

/-- The normal-coordinate function obtained by applying a boundary chart's tangent map to a
section.  Writing it through the canonical trivialization of the target tangent bundle makes its
continuity available from `continuousOn_tangentMapWithin`. -/
noncomputable def chartNormalAlongSection
    (e : AmbientRealC1OpenPartialHomeomorph X)
    (s : (y : X) → TangentSpace (modelWithCornersSelf ℝ ℂ) y)
    (y : X) : ℝ :=
  (((tangentBundleModelSpaceHomeomorph
      (modelWithCornersSelf ℝ (ℝ × ℝ)))
    (tangentMapWithin (modelWithCornersSelf ℝ ℂ)
      (modelWithCornersSelf ℝ (ℝ × ℝ))
      e.toOpenPartialHomeomorph e.toOpenPartialHomeomorph.source
      ⟨y, s y⟩)).2).1

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
set_option backward.isDefEq.respectTransparency false in
theorem chartNormalAlongSection_eq
    (e : AmbientRealC1OpenPartialHomeomorph X)
    (s : (y : X) → TangentSpace (modelWithCornersSelf ℝ ℂ) y)
    {y : X} (hy : y ∈ e.toOpenPartialHomeomorph.source) :
    chartNormalAlongSection e s y =
      ((mfderiv (modelWithCornersSelf ℝ ℂ)
        (modelWithCornersSelf ℝ (ℝ × ℝ))
        e.toOpenPartialHomeomorph y) (s y)).1 := by
  simp only [chartNormalAlongSection,
    tangentBundleModelSpaceHomeomorph_coe,
    tangentMapWithin, mfderivWithin_of_isOpen
      e.toOpenPartialHomeomorph.open_source hy]
  rfl

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X] in
set_option backward.isDefEq.respectTransparency false in
theorem continuousAt_chartNormalAlongSection
    (e : AmbientRealC1OpenPartialHomeomorph X)
    (s : (y : X) → TangentSpace (modelWithCornersSelf ℝ ℂ) y)
    {x : X} (hx : x ∈ e.toOpenPartialHomeomorph.source)
    (hs : ContinuousAt
      (fun y => (⟨y, s y⟩ : TangentBundle (modelWithCornersSelf ℝ ℂ) X)) x) :
    ContinuousAt (chartNormalAlongSection e s) x := by
  let sec : X → TangentBundle (modelWithCornersSelf ℝ ℂ) X :=
    fun y => ⟨y, s y⟩
  let tangentMap : TangentBundle (modelWithCornersSelf ℝ ℂ) X →
      TangentBundle (modelWithCornersSelf ℝ (ℝ × ℝ)) (ℝ × ℝ) :=
    tangentMapWithin (modelWithCornersSelf ℝ ℂ)
      (modelWithCornersSelf ℝ (ℝ × ℝ))
      e.toOpenPartialHomeomorph e.toOpenPartialHomeomorph.source
  let tangentSource : Set (TangentBundle (modelWithCornersSelf ℝ ℂ) X) :=
    Bundle.TotalSpace.proj ⁻¹'
      e.toOpenPartialHomeomorph.source
  have htangentOn : ContinuousOn tangentMap tangentSource := by
    exact e.contMDiffOn_toFun.continuousOn_tangentMapWithin (by norm_num)
      e.toOpenPartialHomeomorph.open_source.uniqueMDiffOn
  have htangentSource : tangentSource ∈ nhds (sec x) := by
    apply (FiberBundle.continuous_proj ℂ
      (TangentSpace (modelWithCornersSelf ℝ ℂ))).continuousAt.preimage_mem_nhds
    exact e.toOpenPartialHomeomorph.open_source.mem_nhds hx
  have htangentAt : ContinuousAt tangentMap (sec x) :=
    htangentOn.continuousAt htangentSource
  have hcoordinate : Continuous
      (fun q : TangentBundle (modelWithCornersSelf ℝ (ℝ × ℝ)) (ℝ × ℝ) =>
        (((tangentBundleModelSpaceHomeomorph
          (modelWithCornersSelf ℝ (ℝ × ℝ))) q).2).1) :=
    (continuous_fst.comp continuous_snd).comp
      (tangentBundleModelSpaceHomeomorph
        (modelWithCornersSelf ℝ (ℝ × ℝ))).continuous
  have h := hcoordinate.continuousAt.comp (htangentAt.comp hs)
  convert h using 1
  funext y
  rfl

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X] in
set_option backward.isDefEq.respectTransparency false in
/-- Around every ambient point there is a smooth tangent section which lies in the inward cone.
At a boundary point it is obtained by smoothly extending the pullback of the standard inward
coordinate vector; away from the closed frontier the zero section suffices. -/
theorem exists_local_smooth_inward_section (K : AmbientC1CompactSurface X) (x : X) :
    ∃ U ∈ nhds x,
      ∃ s : (y : X) → TangentSpace (modelWithCornersSelf ℝ ℂ) y,
        ContMDiffOn (modelWithCornersSelf ℝ ℂ)
          ((modelWithCornersSelf ℝ ℂ).prod
            (modelWithCornersSelf ℝ ℂ)) ∞
          (fun y => (⟨y, s y⟩ : TangentBundle (modelWithCornersSelf ℝ ℂ) X)) U ∧
        ∀ y ∈ U, s y ∈ K.inwardTangentCone y := by
  classical
  by_cases hx : x ∈ frontier K.carrier
  · let e := K.boundaryC1Chart ⟨x, hx⟩
    have hxe : x ∈ e.toOpenPartialHomeomorph.source :=
      K.mem_boundaryC1Chart_source ⟨x, hx⟩
    have heImage : e.toOpenPartialHomeomorph.IsImage K.carrier
        ComplexCoordinateDisk.coordinateHalfPlane :=
      K.boundaryC1Chart_isImage ⟨x, hx⟩
    let v₀ : TangentSpace (modelWithCornersSelf ℝ ℂ) x :=
      chartInwardVector e hxe
    let s : (y : X) → TangentSpace (modelWithCornersSelf ℝ ℂ) y :=
      FiberBundle.extend ℂ v₀
    obtain ⟨W, hW, hsW⟩ := FiberBundle.exists_contMDiffOn_extend
      (k := ∞) (modelWithCornersSelf ℝ ℂ) ℂ v₀
    have hsAt : ContinuousAt
        (fun y => (⟨y, s y⟩ : TangentBundle (modelWithCornersSelf ℝ ℂ) X)) x := by
      exact (FiberBundle.contMDiffAt_extend
        (k := ∞) (modelWithCornersSelf ℝ ℂ) ℂ v₀).continuousAt
    have hnormalCont : ContinuousAt (chartNormalAlongSection e s) x :=
      continuousAt_chartNormalAlongSection e s hxe hsAt
    have hnormalOne : chartNormalAlongSection e s x = 1 := by
      rw [chartNormalAlongSection_eq e s hxe]
      have hsx : s x = chartInwardVector e hxe := by
        simp only [s, v₀, FiberBundle.extend_apply_self]
      rw [hsx]
      rw [mfderiv_chartInwardVector e hxe]
      rfl
    let P : Set X := {y | 0 < chartNormalAlongSection e s y}
    have hP : P ∈ nhds x := by
      have h1 : chartNormalAlongSection e s ⁻¹' Ioi (0 : ℝ) ∈ nhds x :=
        hnormalCont.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by
          rw [hnormalOne]
          exact (show (1 : ℝ) ∈ Ioi 0 by norm_num)))
      filter_upwards [h1] with y hy
      exact hy
    let U := W ∩ e.toOpenPartialHomeomorph.source ∩ P
    have hU : U ∈ nhds x :=
      Filter.inter_mem
        (Filter.inter_mem hW (e.toOpenPartialHomeomorph.open_source.mem_nhds hxe)) hP
    refine ⟨U, hU, s, hsW.mono ?_, ?_⟩
    · exact (inter_subset_left.trans inter_subset_left)
    · intro y hy
      have hyW : y ∈ W := hy.1.1
      have hye : y ∈ e.toOpenPartialHomeomorph.source := hy.1.2
      have hyP : 0 < chartNormalAlongSection e s y := hy.2
      by_cases hyFrontier : y ∈ frontier K.carrier
      · rw [inwardTangentCone, dif_pos hyFrontier]
        apply K.boundaryNormalComponent_pos_of_chart hyFrontier e hye heImage
        rw [← chartNormalAlongSection_eq e s hye]
        exact hyP
      · rw [inwardTangentCone, dif_neg hyFrontier]
        exact mem_univ _
  · let U : Set X := (frontier K.carrier)ᶜ
    let s : (y : X) → TangentSpace (modelWithCornersSelf ℝ ℂ) y := fun _ => 0
    have hU : U ∈ nhds x := isClosed_frontier.isOpen_compl.mem_nhds hx
    refine ⟨U, hU, s, ?_, ?_⟩
    · change ContMDiffOn (modelWithCornersSelf ℝ ℂ)
        ((modelWithCornersSelf ℝ ℂ).prod (modelWithCornersSelf ℝ ℂ))
        ∞
        (zeroSection ℂ (TangentSpace (modelWithCornersSelf ℝ ℂ) : X → Type _)) U
      exact (contMDiff_zeroSection ℝ
        (TangentSpace (modelWithCornersSelf ℝ ℂ) : X → Type _)).contMDiffOn
    · intro y hy
      have hyFrontier : y ∉ frontier K.carrier := hy
      rw [inwardTangentCone, dif_neg hyFrontier]
      exact mem_univ _

omit [ConnectedSpace X] in
/-- Smooth partition of unity patches the compatible local fields into a global ambient vector
field which is strictly inward transverse along the entire compact frontier. -/
theorem exists_smooth_inward_transverseField (K : AmbientC1CompactSurface X) :
    ∃ v : Cₛ^∞⟮(modelWithCornersSelf ℝ ℂ); ℂ,
        (TangentSpace (modelWithCornersSelf ℝ ℂ) : X → Type _)⟯,
      ∀ x : X, v x ∈ K.inwardTangentCone x := by
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  let _ : SigmaCompactSpace X := inferInstance
  exact exists_contMDiffSection_forall_mem_convex_of_local
    (I := modelWithCornersSelf ℝ ℂ)
    (F_fiber := ℂ) (n := (⊤ : ℕ∞))
    (TangentSpace (modelWithCornersSelf ℝ ℂ) : X → Type _)
    K.inwardTangentCone K.convex_inwardTangentCone
    K.exists_local_smooth_inward_section

/-- A fixed smooth inward-transverse ambient vector field. -/
noncomputable def smoothInwardTransverseField (K : AmbientC1CompactSurface X) :
    Cₛ^∞⟮(modelWithCornersSelf ℝ ℂ); ℂ,
      (TangentSpace (modelWithCornersSelf ℝ ℂ) : X → Type _)⟯ :=
  Classical.choose K.exists_smooth_inward_transverseField

omit [ConnectedSpace X] in
theorem smoothInwardTransverseField_mem_cone (K : AmbientC1CompactSurface X) (x : X) :
    K.smoothInwardTransverseField x ∈ K.inwardTangentCone x :=
  Classical.choose_spec K.exists_smooth_inward_transverseField x

omit [ConnectedSpace X] in
theorem smoothInwardTransverseField_boundaryNormal_pos
    (K : AmbientC1CompactSurface X) {x : X} (hx : x ∈ frontier K.carrier) :
    0 < K.boundaryNormalComponent x hx (K.smoothInwardTransverseField x) := by
  have h := K.smoothInwardTransverseField_mem_cone x
  rw [inwardTangentCone, dif_pos hx] at h
  exact h

omit [ConnectedSpace X] in
theorem smoothInwardTransverseField_contMDiff (K : AmbientC1CompactSurface X) :
    ContMDiff (modelWithCornersSelf ℝ ℂ)
      ((modelWithCornersSelf ℝ ℂ).prod (modelWithCornersSelf ℝ ℂ))
      ∞
      (fun x => (⟨x, K.smoothInwardTransverseField x⟩ :
        TangentBundle (modelWithCornersSelf ℝ ℂ) X)) :=
  K.smoothInwardTransverseField.contMDiff

end AmbientC1CompactSurface

end

end Submission
