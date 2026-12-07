import Submission.BoundaryUniformFlow
import Submission.BoundaryComponentCircleC1

open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set
open Function

noncomputable section

namespace AmbientC1CompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

local notation "realModel" => modelWithCornersSelf ℝ ℂ
local notation "realLine" => modelWithCornersSelf ℝ ℝ

local instance uniformC1FlowRealManifold : IsManifold realModel 1 X :=
  complex_c1_manifold_is_real_c1

/-- The component-wide flow is jointly `C¹` on its uniform time band.  Locally it agrees, by
uniqueness of integral curves, with one member of the finite cover by jointly `C¹` flows. -/
theorem boundaryFlow_contMDiffOn (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod realLine) realModel 1 (K.boundaryFlow c)
      (univ ×ˢ Ioo (-K.boundaryUniformTimeRadius c)
        (K.boundaryUniformTimeRadius c)) := by
  let _ : IsManifold realLine 1 (K.BoundaryComponentType c) :=
    K.isManifold_one_boundaryComponentC1 c
  intro zt hzt
  obtain ⟨p, hp, hzp⟩ := K.exists_boundaryFlowCenter c zt.1
  let Fp := K.localInwardFlowAt (K.boundaryComponentInclusion c p)
  let g : K.BoundaryComponentType c × ℝ → X := fun wt =>
    Fp.flow (K.boundaryComponentInclusion c wt.1, wt.2)
  have hu := K.boundaryUniformTimeRadius_lt_local c hp
  have htime : zt.2 ∈ Ioo (-Fp.timeRadius) Fp.timeRadius :=
    (Ioo_subset_Ioo (neg_le_neg hu.le) hu.le) hzt.2
  have hmap : (K.boundaryComponentInclusion c zt.1, zt.2) ∈
      Fp.source ×ˢ Ioo (-Fp.timeRadius) Fp.timeRadius := ⟨hzp, htime⟩
  have hFpAt : ContMDiffAt ((modelWithCornersSelf ℝ ℂ).prod realLine) realModel 1 Fp.flow
      (K.boundaryComponentInclusion c zt.1, zt.2) :=
    (Fp.contMDiffOn_flow _ hmap).contMDiffAt
      ((Fp.isOpen_source.prod isOpen_Ioo).mem_nhds hmap)
  have hinputAt : ContMDiffAt ((modelWithCornersSelf ℝ ℝ).prod realLine)
      ((modelWithCornersSelf ℝ ℂ).prod realLine) 1
      (fun wt : K.BoundaryComponentType c × ℝ =>
        (K.boundaryComponentInclusion c wt.1, wt.2)) zt := by
    exact (((BoundaryComponentType.contMDiff_boundaryComponentInclusion K c) zt.1).comp zt
      (contMDiffAt_fst (I := realLine) (J := realLine))).prodMk
        (contMDiffAt_snd (I := realLine) (J := realLine))
  have hgAt : ContMDiffAt ((modelWithCornersSelf ℝ ℝ).prod realLine) realModel 1 g zt := by
    exact hFpAt.comp zt hinputAt
  apply hgAt.contMDiffWithinAt.congr_of_eventuallyEq_of_mem
  · have hV : K.boundaryComponentInclusion c ⁻¹' Fp.source ∈ nhds zt.1 :=
      (Fp.isOpen_source.preimage (K.boundaryComponentInclusion_continuous c)).mem_nhds hzp
    have hVprod :
        (K.boundaryComponentInclusion c ⁻¹' Fp.source) ×ˢ (univ : Set ℝ) ∈ nhds zt :=
      prod_mem_nhds hV Filter.univ_mem
    have hVwithin :
        (K.boundaryComponentInclusion c ⁻¹' Fp.source) ×ˢ (univ : Set ℝ) ∈
          nhdsWithin zt (univ ×ˢ Ioo (-K.boundaryUniformTimeRadius c)
            (K.boundaryUniformTimeRadius c)) :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨_, hVprod, inter_subset_left⟩
    filter_upwards [hVwithin, self_mem_nhdsWithin] with wt hwtV hwtD
    exact K.boundaryFlow_eq_localInwardFlow c hp hwtV.1 hwtD.2
  · exact hzt

end AmbientC1CompactSurface

end

end Submission
