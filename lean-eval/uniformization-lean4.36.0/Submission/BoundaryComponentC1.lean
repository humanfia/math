import Submission.BoundaryC1Atlas
import Submission.ManifoldC1Splice
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere

open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set

noncomputable section

namespace AmbientC1CompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

namespace BoundaryComponentType

variable (K : AmbientC1CompactSurface X)
  (c : ConnectedComponents (frontier K.carrier))

local instance boundaryComponentIsManifoldOne :
    IsManifold (modelWithCornersSelf ℝ ℝ) 1 (K.BoundaryComponentType c) :=
  K.isManifold_one_boundaryComponentC1 c

/-- The selected edge coordinate, extended constantly beyond the unit interval. -/
noncomputable def arcEdgeCoordinateExtension (e : ArcEdge K c) (t : ℝ) : ℝ :=
  (arcEdgeSup K c e - arcEdgeInf K c e) * smoothStepClamped t +
    arcEdgeInf K c e

omit [ConnectedSpace X] [SecondCountableTopology X] [IsManifold mℂ 1 X] in
theorem contDiff_arcEdgeCoordinateExtension (e : ArcEdge K c) :
    ContDiff ℝ 1 (arcEdgeCoordinateExtension K c e) := by
  unfold arcEdgeCoordinateExtension
  exact (contDiff_const.mul contDiff_one_smoothStepClamped).add contDiff_const

omit [ConnectedSpace X] [SecondCountableTopology X] [IsManifold mℂ 1 X] in
theorem fderiv_arcEdgeCoordinateExtension_zero (e : ArcEdge K c) :
    fderiv ℝ (arcEdgeCoordinateExtension K c e) 0 = 0 := by
  let A : ℝ → ℝ := fun s =>
    (arcEdgeSup K c e - arcEdgeInf K c e) * s + arcEdgeInf K c e
  change fderiv ℝ (A ∘ smoothStepClamped) 0 = 0
  rw [fderiv_comp 0 (by dsimp only [A]; fun_prop)
    contDiff_one_smoothStepClamped.contDiffAt.differentiableAt_one,
    fderiv_smoothStepClamped_zero, ContinuousLinearMap.comp_zero]

omit [ConnectedSpace X] [SecondCountableTopology X] [IsManifold mℂ 1 X] in
theorem fderiv_arcEdgeCoordinateExtension_one (e : ArcEdge K c) :
    fderiv ℝ (arcEdgeCoordinateExtension K c e) 1 = 0 := by
  let A : ℝ → ℝ := fun s =>
    (arcEdgeSup K c e - arcEdgeInf K c e) * s + arcEdgeInf K c e
  change fderiv ℝ (A ∘ smoothStepClamped) 1 = 0
  rw [fderiv_comp 1 (by dsimp only [A]; fun_prop)
    contDiff_one_smoothStepClamped.contDiffAt.differentiableAt_one,
    fderiv_smoothStepClamped_one, ContinuousLinearMap.comp_zero]

omit [ConnectedSpace X] [SecondCountableTopology X] [IsManifold mℂ 1 X] in
theorem arcEdgeCoordinateExtension_mem_Icc (e : ArcEdge K c) (t : ℝ) :
    arcEdgeCoordinateExtension K c e t ∈
      Icc (arcEdgeInf K c e) (arcEdgeSup K c e) := by
  have hstep := smoothStepClamped_mem_unitInterval t
  rcases hstep with ⟨hstep0, hstep1⟩
  constructor <;> dsimp only [arcEdgeCoordinateExtension] <;>
    nlinarith [arcEdgeInf_lt_arcEdgeSup K c e]

omit [ConnectedSpace X] [SecondCountableTopology X] [IsManifold mℂ 1 X] in
theorem arcEdgeCoordinateExtension_mem_chartTarget (e : ArcEdge K c) (t : ℝ) :
    arcEdgeCoordinateExtension K c e t ∈
      (realChartAt K c (arcEdgeCenter K c e)).target :=
  arcEdgeIcc_subset_chart_target K c e
    (arcEdgeCoordinateExtension_mem_Icc K c e t)

omit [ConnectedSpace X] [SecondCountableTopology X] [IsManifold mℂ 1 X] in
theorem arcEdgeForwardPath_extend_eq_chartSymm (e : ArcEdge K c) (t : ℝ) :
    (arcEdgeForwardPath K c e).extend t =
      (realChartAt K c (arcEdgeCenter K c e)).symm
        (arcEdgeCoordinateExtension K c e t) := by
  by_cases ht0 : t ≤ 0
  · rw [Path.extend_of_le_zero _ ht0]
    unfold arcEdgeCoordinateExtension
    rw [smoothStepClamped_eq_zero_of_le ht0]
    simp [arcEdgeLeftEndpoint]
  by_cases ht1 : 1 ≤ t
  · rw [Path.extend_of_one_le _ ht1]
    unfold arcEdgeCoordinateExtension
    rw [smoothStepClamped_eq_one_of_le ht1]
    simp [arcEdgeRightEndpoint]
  · have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨le_of_not_ge ht0, le_of_not_ge ht1⟩
    rw [Path.extend_apply _ ht]
    change (realChartAt K c (arcEdgeCenter K c e)).symm
        (((iccHomeoI (arcEdgeInf K c e) (arcEdgeSup K c e)
          (arcEdgeInf_lt_arcEdgeSup K c e)).symm
            (smoothStepHomeomorph ⟨t, ht⟩) :
              Icc (arcEdgeInf K c e) (arcEdgeSup K c e)) : ℝ) = _
    apply congrArg (realChartAt K c (arcEdgeCenter K c e)).symm
    simp only [iccHomeoI_symm_apply_coe, smoothStepHomeomorph_apply]
    simp [arcEdgeCoordinateExtension, smoothStepClamped_eq_smoothStep_projIcc,
      Set.projIcc_of_mem zero_le_one ht]

omit [ConnectedSpace X] [SecondCountableTopology X] [IsManifold mℂ 1 X] in
/-- A smoothly flattened edge remains `C¹` after its path extension is made constant outside
`[0,1]`. -/
theorem contMDiff_arcEdgeForwardPath_extend (e : ArcEdge K c) :
    ContMDiff 𝓘(ℝ) (modelWithCornersSelf ℝ ℝ) 1
      (arcEdgeForwardPath K c e).extend := by
  have hcoord : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1
      (arcEdgeCoordinateExtension K c e) :=
    (contDiff_arcEdgeCoordinateExtension K c e).contMDiff
  have hsymm : ContMDiff 𝓘(ℝ) (modelWithCornersSelf ℝ ℝ) 1
      ((realChartAt K c (arcEdgeCenter K c e)).symm ∘
        arcEdgeCoordinateExtension K c e) :=
    (contMDiffOn_chart_symm (I := modelWithCornersSelf ℝ ℝ)
      (x := arcEdgeCenter K c e)).comp_contMDiff hcoord
        (arcEdgeCoordinateExtension_mem_chartTarget K c e)
  exact hsymm.congr fun t => arcEdgeForwardPath_extend_eq_chartSymm K c e t

omit [ConnectedSpace X] [SecondCountableTopology X] [IsManifold mℂ 1 X] in
theorem c1FlatPath_arcEdgeForwardPath (e : ArcEdge K c) :
    C1FlatPath (modelWithCornersSelf ℝ ℝ) (arcEdgeForwardPath K c e) := by
  let u := arcEdgeCoordinateExtension K c e
  let h := (realChartAt K c (arcEdgeCenter K c e)).symm
  have hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 u :=
    (contDiff_arcEdgeCoordinateExtension K c e).contMDiff
  have hh : ContMDiffOn (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ ℝ) 1 h
      (realChartAt K c (arcEdgeCenter K c e)).target :=
    contMDiffOn_chart_symm
  have hcomp : ContMDiff 𝓘(ℝ) (modelWithCornersSelf ℝ ℝ) 1 (h ∘ u) :=
    hh.comp_contMDiff hu (arcEdgeCoordinateExtension_mem_chartTarget K c e)
  have heq : (arcEdgeForwardPath K c e).extend = h ∘ u := by
    funext t
    exact arcEdgeForwardPath_extend_eq_chartSymm K c e t
  refine ⟨contMDiff_arcEdgeForwardPath_extend K c e, ?_, ?_⟩
  · let q := (arcEdgeForwardPath K c e).extend 0
    let G : ℝ → ℝ := extChartAt (modelWithCornersSelf ℝ ℝ) q ∘ h
    have hhAt : ContMDiffAt (modelWithCornersSelf ℝ ℝ)
        (modelWithCornersSelf ℝ ℝ) 1 h (u 0) :=
      (hh (u 0) (arcEdgeCoordinateExtension_mem_chartTarget K c e 0)).contMDiffAt
        ((realChartAt K c (arcEdgeCenter K c e)).open_target.mem_nhds
          (arcEdgeCoordinateExtension_mem_chartTarget K c e 0))
    have hhu0 : h (u 0) = q := by
      exact (congrFun heq 0).symm
    have hG : ContDiffAt ℝ 1 G (u 0) := by
      have hext : ContMDiffAt (modelWithCornersSelf ℝ ℝ) 𝓘(ℝ) 1
          (extChartAt (modelWithCornersSelf ℝ ℝ) q) (h (u 0)) := by
        rw [hhu0]
        exact contMDiffAt_extChartAt
      exact (hext.comp (u 0) hhAt).contDiffAt
    have hfun :
        extChartAt (modelWithCornersSelf ℝ ℝ) q ∘
            (arcEdgeForwardPath K c e).extend = G ∘ u := by
      rw [heq]
      rfl
    change fderiv ℝ (extChartAt (modelWithCornersSelf ℝ ℝ) q ∘
      (arcEdgeForwardPath K c e).extend) 0 = 0
    rw [hfun, fderiv_comp 0 hG.differentiableAt_one
      (contDiff_arcEdgeCoordinateExtension K c e).differentiable_one.differentiableAt,
      fderiv_arcEdgeCoordinateExtension_zero,
      ContinuousLinearMap.comp_zero]
  · let q := (arcEdgeForwardPath K c e).extend 1
    let G : ℝ → ℝ := extChartAt (modelWithCornersSelf ℝ ℝ) q ∘ h
    have hhAt : ContMDiffAt (modelWithCornersSelf ℝ ℝ)
        (modelWithCornersSelf ℝ ℝ) 1 h (u 1) :=
      (hh (u 1) (arcEdgeCoordinateExtension_mem_chartTarget K c e 1)).contMDiffAt
        ((realChartAt K c (arcEdgeCenter K c e)).open_target.mem_nhds
          (arcEdgeCoordinateExtension_mem_chartTarget K c e 1))
    have hhu1 : h (u 1) = q := by
      exact (congrFun heq 1).symm
    have hG : ContDiffAt ℝ 1 G (u 1) := by
      have hext : ContMDiffAt (modelWithCornersSelf ℝ ℝ) 𝓘(ℝ) 1
          (extChartAt (modelWithCornersSelf ℝ ℝ) q) (h (u 1)) := by
        rw [hhu1]
        exact contMDiffAt_extChartAt
      exact (hext.comp (u 1) hhAt).contDiffAt
    have hfun :
        extChartAt (modelWithCornersSelf ℝ ℝ) q ∘
            (arcEdgeForwardPath K c e).extend = G ∘ u := by
      rw [heq]
      rfl
    change fderiv ℝ (extChartAt (modelWithCornersSelf ℝ ℝ) q ∘
      (arcEdgeForwardPath K c e).extend) 1 = 0
    rw [hfun, fderiv_comp 1 hG.differentiableAt_one
      (contDiff_arcEdgeCoordinateExtension K c e).differentiable_one.differentiableAt,
      fderiv_arcEdgeCoordinateExtension_one,
      ContinuousLinearMap.comp_zero]

omit [ConnectedSpace X] [SecondCountableTopology X] [IsManifold mℂ 1 X] in
theorem c1FlatPath_orientedArcEdgePath (d : OrientedArcEdge K c) :
    C1FlatPath (modelWithCornersSelf ℝ ℝ) (orientedArcEdgePath K c d) := by
  rcases d with ⟨e, b⟩
  cases b
  · exact c1FlatPath_arcEdgeForwardPath K c e
  · exact (c1FlatPath_arcEdgeForwardPath K c e).symm

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
theorem c1FlatPath_pathConcatNonempty {n : ℕ}
    (p : Fin (n + 2) → K.BoundaryComponentType c)
    (F : (i : Fin (n + 1)) → Path (p i.castSucc) (p i.succ))
    (hF : ∀ i, C1FlatPath (modelWithCornersSelf ℝ ℝ) (F i)) :
    C1FlatPath (modelWithCornersSelf ℝ ℝ) (pathConcatNonempty p F) := by
  induction n with
  | zero =>
      exact (hF 0).cast (congrArg p (Fin.ext rfl)) (congrArg p (Fin.ext rfl))
  | succ n ih =>
      let p' := p ∘ Fin.castSucc
      let F' : (i : Fin (n + 1)) → Path (p' i.castSucc) (p' i.succ) :=
        fun i => F i.castSucc
      have hF' : ∀ i, C1FlatPath (modelWithCornersSelf ℝ ℝ) (F' i) :=
        fun i => hF i.castSucc
      have hinitial : C1FlatPath (modelWithCornersSelf ℝ ℝ)
          (pathConcatNonempty p' F') := ih p' F' hF'
      exact (hinitial.trans (hF (Fin.last (n + 1)))).cast
        (congrArg p (Fin.ext rfl)) (congrArg p (Fin.ext rfl))

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [IsManifold mℂ 1 X] in
theorem c1FlatPath_pathConcatPositive {n : ℕ} (hn : 0 < n)
    (p : Fin (n + 1) → K.BoundaryComponentType c)
    (F : (i : Fin n) → Path (p i.castSucc) (p i.succ))
    (hF : ∀ i, C1FlatPath (modelWithCornersSelf ℝ ℝ) (F i)) :
    C1FlatPath (modelWithCornersSelf ℝ ℝ) (pathConcatPositive hn p F) := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n => exact c1FlatPath_pathConcatNonempty K c p F hF

omit [ConnectedSpace X] [SecondCountableTopology X] [IsManifold mℂ 1 X] in
/-- The full cyclic edge traversal is `C¹` and flat at the final seam. -/
theorem c1FlatPath_orientedArcEdgeCyclePath (d₀ : OrientedArcEdge K c) :
    C1FlatPath (modelWithCornersSelf ℝ ℝ)
      (orientedArcEdgeCyclePath K c d₀) := by
  apply c1FlatPath_pathConcatPositive K c
  intro i
  change C1FlatPath (modelWithCornersSelf ℝ ℝ)
    ((orientedArcEdgePath K c
      (((orientedArcEdgeSuccessor K c) ^ i.val) d₀)).cast rfl
        (orientedArcEdgeCycleVertex_succ_eq_finish K c d₀ i))
  exact (c1FlatPath_orientedArcEdgePath K c
    (((orientedArcEdgeSuccessor K c) ^ i.val) d₀)).cast rfl
      (orientedArcEdgeCycleVertex_succ_eq_finish K c d₀ i)

end BoundaryComponentType

end AmbientC1CompactSurface

end

end Submission
