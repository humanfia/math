import Submission.BoundaryFlowCollar
import Submission.BoundaryUniformC1Flow
import Submission.IFT.LocalDiffeomorph

open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set
open Topology
open TopologicalSpace

noncomputable section

namespace AmbientC1CompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

local notation "realModel" => modelWithCornersSelf ℝ ℂ
local notation "realLine" => modelWithCornersSelf ℝ ℝ

local instance collarC1RealManifold : IsManifold realModel 1 X :=
  complex_c1_manifold_is_real_c1

/-- Time reflection preserves joint `C¹` regularity of the component flow. -/
theorem reflectedBoundaryFlow_contMDiffOn_one (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod realLine) realModel 1
      (K.reflectedBoundaryFlow c)
      (univ ×ˢ Ioo (-K.boundaryComponentCollarRadius c)
        (K.boundaryComponentCollarRadius c)) := by
  let _ : IsManifold realLine 1 (K.BoundaryComponentType c) :=
    K.isManifold_one_boundaryComponentC1 c
  let reflectTime : K.BoundaryComponentType c × ℝ →
      K.BoundaryComponentType c × ℝ := fun zt => (zt.1, -zt.2)
  have hreflect : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod realLine)
      ((modelWithCornersSelf ℝ ℝ).prod realLine) 1 reflectTime := by
    exact contMDiff_fst.prodMk contMDiff_snd.neg
  have hmaps : MapsTo reflectTime
      (univ ×ˢ Ioo (-K.boundaryComponentCollarRadius c)
        (K.boundaryComponentCollarRadius c))
      (univ ×ˢ Ioo (-K.boundaryUniformTimeRadius c)
        (K.boundaryUniformTimeRadius c)) := by
    rintro ⟨z, t⟩ ⟨_hz, ht⟩
    refine ⟨mem_univ z, ?_⟩
    have hru := K.boundaryComponentCollarRadius_lt_uniform c
    constructor <;> dsimp only [reflectTime] <;> linarith [ht.1, ht.2, hru]
  have hcomp := (K.boundaryFlow_contMDiffOn c).comp hreflect.contMDiffOn hmaps
  exact hcomp.congr fun _ _ => rfl

/-- The reflected flow is `C¹` on the final open collar band. -/
theorem reflectedBoundaryFlow_contMDiffOn_openCollar
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod realLine) realModel 1
      (K.reflectedBoundaryFlow c) (K.openBoundaryCollarSet c) := by
  exact (K.reflectedBoundaryFlow_contMDiffOn_one c).mono fun q hq =>
    ⟨hq.1, ⟨
      (neg_lt_neg (K.globalBoundaryCollarRadius_lt_componentRadius c)).trans hq.2.1,
      hq.2.2.trans (K.globalBoundaryCollarRadius_lt_componentRadius c)⟩⟩

/-- The final collar band as an open submanifold of the product of the boundary component with
the time line. -/
noncomputable def openBoundaryCollarOpens (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    Opens (K.BoundaryComponentType c × ℝ) :=
  ⟨K.openBoundaryCollarSet c, isOpen_univ.prod isOpen_Ioo⟩

abbrev OpenBoundaryCollarC1Domain (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) := K.openBoundaryCollarOpens c

/-- The coercion-to-sort of a bundled open set and the subtype of its carrier set are canonically
homeomorphic.  This makes the conversion explicit when reusing results proved for an unbundled
set subtype. -/
def opensCarrierHomeomorph {A : Type*} [TopologicalSpace A]
    (U : Opens A) : U ≃ₜ (U : Set A) where
  toFun q := ⟨q.1, q.2⟩
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- Restriction of the ambient reflected flow to its open collar domain. -/
noncomputable def boundaryComponentC1CollarMap (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    K.OpenBoundaryCollarC1Domain c → X := fun q => K.reflectedBoundaryFlow c q.1

/-- The globally defined component collar is genuinely jointly `C¹`. -/
theorem boundaryComponentC1CollarMap_contMDiff
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ContMDiff ((modelWithCornersSelf ℝ ℝ).prod realLine) realModel 1
      (K.boundaryComponentC1CollarMap c) := by
  let _ : IsManifold realLine 1 (K.BoundaryComponentType c) :=
    K.isManifold_one_boundaryComponentC1 c
  intro q
  have hamb : ContMDiffAt ((modelWithCornersSelf ℝ ℝ).prod realLine)
      realModel 1 (K.reflectedBoundaryFlow c) q.1 :=
    (K.reflectedBoundaryFlow_contMDiffOn_openCollar c q.1 q.2).contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds q.2)
  have hsub : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod realLine)
      ((modelWithCornersSelf ℝ ℝ).prod realLine) 1
      (Subtype.val : K.OpenBoundaryCollarC1Domain c →
        K.BoundaryComponentType c × ℝ) :=
    contMDiff_subtype_val
  exact hamb.comp q (hsub q)

theorem boundaryComponentC1CollarMap_isEmbedding
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    IsEmbedding (K.boundaryComponentC1CollarMap c) := by
  have hsub : (K.openBoundaryCollarOpens c :
      Set (K.BoundaryComponentType c × ℝ)) ⊆ K.closedBoundaryCollarSet c :=
    K.openBoundaryCollarSet_subset_closedBoundaryCollarSet c
  let e := opensCarrierHomeomorph (K.openBoundaryCollarOpens c)
  have he : IsEmbedding e := e.isEmbedding
  have hset : IsEmbedding
      (K.closedBoundaryCollarMap c ∘ Set.inclusion hsub) :=
    (K.closedBoundaryCollarMap_isClosedEmbedding c).isEmbedding.comp
      (Topology.IsEmbedding.inclusion hsub)
  have h := hset.comp he
  convert h using 1
  funext q
  rfl

omit [T2Space X] [SecondCountableTopology X] in
set_option backward.isDefEq.respectTransparency false in
/-- In a boundary chart, the derivative of the boundary-component inclusion is the standard
inclusion of the tangential line into the coordinate plane. -/
theorem boundaryComponentInclusion_chart_mfderiv (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) :
    letI := K.chartedSpaceBoundaryC1
    letI := K.chartedSpaceBoundaryComponentC1 c
    let e := K.boundaryC1Chart z.1
    mfderiv realLine (modelWithCornersSelf ℝ (ℝ × ℝ))
      (e.toOpenPartialHomeomorph ∘ K.boundaryComponentInclusion c) z =
      ContinuousLinearMap.inr ℝ ℝ ℝ := by
  let _ := K.chartedSpaceBoundaryC1
  let _ : IsManifold realLine 1 (frontier K.carrier) := K.isManifold_one_boundaryC1
  let _ := K.chartedSpaceBoundaryComponentC1 c
  let _ : IsManifold realLine 1 (K.BoundaryComponentType c) :=
    K.isManifold_one_boundaryComponentC1 c
  let e := K.boundaryC1Chart z.1
  let f : K.BoundaryComponentType c → ℝ × ℝ :=
    e.toOpenPartialHomeomorph ∘ K.boundaryComponentInclusion c
  have hzSource : K.boundaryComponentInclusion c z ∈ e.toOpenPartialHomeomorph.source :=
    K.mem_boundaryC1Chart_source z.1
  have hfMD : MDifferentiableAt realLine (modelWithCornersSelf ℝ (ℝ × ℝ)) f z := by
    have heMD := e.mdifferentiable.mdifferentiableAt hzSource
    exact heMD.comp z
      ((BoundaryComponentType.contMDiff_boundaryComponentInclusion K c z).mdifferentiableAt
        one_ne_zero)
  change mfderiv realLine (modelWithCornersSelf ℝ (ℝ × ℝ)) f z = _
  rw [hfMD.mfderiv, (modelWithCornersSelf ℝ ℝ).range_eq_univ, fderivWithin_univ]
  let a : ℝ := chartAt ℝ z z
  change fderiv ℝ (f ∘ (chartAt ℝ z).symm) a = _
  have htarget : (chartAt ℝ z).target ∈ nhds a :=
    (chartAt ℝ z).open_target.mem_nhds
      ((chartAt ℝ z).map_source (mem_chart_source ℝ z))
  have heq : (f ∘ (chartAt ℝ z).symm) =ᶠ[nhds a]
      (fun s : ℝ => (0, s)) := by
    filter_upwards [htarget] with s hs
    let q : K.BoundaryComponentType c := (chartAt ℝ z).symm s
    have hqSource : q ∈ (chartAt ℝ z).source := (chartAt ℝ z).mapsTo_symm hs
    have hqAmbient : q.1 ∈ (K.boundaryRealC1Chart z.1).source := by
      rw [TopologicalSpace.Opens.chartAt_eq,
        OpenPartialHomeomorph.subtypeRestr_source] at hqSource
      exact hqSource
    have hqE : K.boundaryComponentInclusion c q ∈ e.toOpenPartialHomeomorph.source :=
      (K.mem_boundaryRealC1Chart_source_iff z.1 q.1).mp hqAmbient
    have hqLine : e.toOpenPartialHomeomorph (K.boundaryComponentInclusion c q) ∈
        coordinateBoundaryLine := by
      rw [← frontier_coordinateHalfPlane]
      exact ((K.boundaryC1Chart_isImage z.1).frontier.apply_mem_iff hqE).mpr q.1.2
    have hsecond := K.boundaryRealC1Chart_apply z.1 q.1 hqAmbient
    have hchart : (chartAt ℝ z) q = K.boundaryRealC1Chart z.1 q.1 := rfl
    have hright : (chartAt ℝ z) q = s := (chartAt ℝ z).right_inv hs
    apply Prod.ext
    · exact hqLine
    · change (e.toOpenPartialHomeomorph q.1.1).2 = s
      rw [show e = K.boundaryC1Chart z.1 from rfl, ← hsecond, ← hchart, hright]
  rw [heq.fderiv_eq]
  have h := ((hasFDerivAt_const (𝕜 := ℝ) (x := a) (c := (0 : ℝ))).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) a)).fderiv
  have h' : fderiv ℝ (fun s : ℝ => ((0 : ℝ), s)) a =
      ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ ℝ) := by
    simpa only [id_eq] using h
  rw [h']
  apply ContinuousLinearMap.ext
  intro x
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Time reflection makes the normal coordinate derivative of the component flow strictly
negative at the zero slice. -/
theorem reflectedBoundaryFlow_chart_time_mfderiv_fst_neg
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) :
    letI := K.chartedSpaceBoundaryC1
    letI := K.chartedSpaceBoundaryComponentC1 c
    let e := K.boundaryC1Chart z.1
    ((mfderiv realLine (modelWithCornersSelf ℝ (ℝ × ℝ))
      (fun t : ℝ => e.toOpenPartialHomeomorph
        (K.reflectedBoundaryFlow c (z, t))) 0) 1).1 < 0 := by
  dsimp only
  let _ := K.chartedSpaceBoundaryC1
  let _ : IsManifold realLine 1 (frontier K.carrier) := K.isManifold_one_boundaryC1
  let _ := K.chartedSpaceBoundaryComponentC1 c
  let _ : IsManifold realLine 1 (K.BoundaryComponentType c) :=
    K.isManifold_one_boundaryComponentC1 c
  let e := K.boundaryC1Chart z.1
  let g : ℝ → ℝ × ℝ := fun t => e.toOpenPartialHomeomorph
    (K.reflectedBoundaryFlow c (z, t))
  have hzeroUniform : (0 : ℝ) ∈ Ioo (-K.boundaryUniformTimeRadius c)
      (K.boundaryUniformTimeRadius c) := by
    simpa only [mem_Ioo, neg_lt_zero] using
      And.intro (K.boundaryUniformTimeRadius_pos c) (K.boundaryUniformTimeRadius_pos c)
  have hzeroComponent : (0 : ℝ) ∈ Ioo (-K.boundaryComponentCollarRadius c)
      (K.boundaryComponentCollarRadius c) := by
    simpa only [mem_Ioo, neg_lt_zero] using
      And.intro (K.boundaryComponentCollarRadius_pos c)
        (K.boundaryComponentCollarRadius_pos c)
  have hzSource : K.boundaryComponentInclusion c z ∈ e.toOpenPartialHomeomorph.source :=
    K.mem_boundaryC1Chart_source z.1
  have hflowAt : ContMDiffAt realLine realModel 1
      (fun t : ℝ => K.reflectedBoundaryFlow c (z, t)) 0 := by
    have hpair : ContMDiffAt realLine ((modelWithCornersSelf ℝ ℝ).prod realLine) 1
        (fun t : ℝ => (z, t)) 0 := contMDiffAt_const.prodMk contMDiffAt_id
    have hjoint := (K.reflectedBoundaryFlow_contMDiffOn_one c (z, 0)
      ⟨mem_univ z, hzeroComponent⟩).contMDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ z, hzeroComponent⟩)
    exact hjoint.comp 0 hpair
  have heAt : ContMDiffAt realModel (modelWithCornersSelf ℝ (ℝ × ℝ)) 1
      e.toOpenPartialHomeomorph (K.boundaryComponentInclusion c z) :=
    (e.contMDiffOn_toFun _ hzSource).contMDiffAt
      (e.toOpenPartialHomeomorph.open_source.mem_nhds hzSource)
  have hgAt : ContDiffAt ℝ 1 g 0 := by
    have heAt' : ContMDiffAt realModel (modelWithCornersSelf ℝ (ℝ × ℝ)) 1
        e.toOpenPartialHomeomorph (K.reflectedBoundaryFlow c (z, 0)) := by
      simpa only [reflectedBoundaryFlow_zero] using heAt
    have h := heAt'.comp 0 hflowAt
    change ContDiffAt ℝ 1
      (e.toOpenPartialHomeomorph ∘
        fun t : ℝ => K.reflectedBoundaryFlow c (z, t)) 0
    exact h.contDiffAt
  have hcalc : HasDerivAt (fun t : ℝ => (g t).1)
      (((fderiv ℝ g 0) 1).1) 0 := by
    have hgF := hgAt.differentiableAt_one.hasFDerivAt
    have hfst := hgF.fst.hasDerivAt
    simpa using hfst
  have hzFlowSource : K.boundaryFlow c (z, 0) ∈ e.toOpenPartialHomeomorph.source := by
    simpa only [boundaryFlow_zero] using hzSource
  have hbase := K.boundaryFlow_chartNormal_hasDerivAt c e z hzeroUniform hzFlowSource
  have hbaseEq : chartNormalAlongSection e K.smoothInwardTransverseField
      (K.boundaryFlow c (z, 0)) =
      K.boundaryNormalComponent (K.boundaryComponentInclusion c z) z.1.2
        (K.smoothInwardTransverseField (K.boundaryComponentInclusion c z)) := by
    rw [boundaryFlow_zero]
    exact chartNormalAlongSection_eq e K.smoothInwardTransverseField hzSource
  have hpos : 0 < chartNormalAlongSection e K.smoothInwardTransverseField
      (K.boundaryFlow c (z, 0)) := by
    rw [hbaseEq]
    exact K.smoothInwardTransverseField_boundaryNormal_pos z.1.2
  have href : HasDerivAt (fun t : ℝ => (g t).1)
      (- chartNormalAlongSection e K.smoothInwardTransverseField
        (K.boundaryFlow c (z, 0))) 0 := by
    have hbaseNeg : HasDerivAt
        (fun t : ℝ => (e.toOpenPartialHomeomorph
          (K.boundaryFlow c (z, t))).1)
        (chartNormalAlongSection e K.smoothInwardTransverseField
          (K.boundaryFlow c (z, 0))) (-(0 : ℝ)) := by
      simpa using hbase
    have hc := hbaseNeg.comp 0 (hasDerivAt_neg (0 : ℝ))
    have hc' : HasDerivAt
        ((fun t : ℝ => (e.toOpenPartialHomeomorph
          (K.boundaryFlow c (z, t))).1) ∘ Neg.neg)
        (- chartNormalAlongSection e K.smoothInwardTransverseField
          (K.boundaryFlow c (z, 0))) 0 := by
      simpa only [mul_neg, mul_one] using hc
    apply hc'.congr_of_eventuallyEq
    filter_upwards [] with t
    rfl
  have heq := hcalc.unique href
  rw [mfderiv_eq_fderiv]
  change ((fderiv ℝ g 0) 1).1 < 0
  rw [heq]
  exact neg_neg_of_pos hpos

set_option backward.isDefEq.respectTransparency false in
/-- The tangential and reflected transverse derivatives are linearly independent at the zero
slice, so the differential of the component flow is injective there. -/
theorem reflectedBoundaryFlow_mfderiv_injective_at_zero
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) :
    letI := K.chartedSpaceBoundaryC1
    letI := K.chartedSpaceBoundaryComponentC1 c
    Function.Injective
      (mfderiv ((modelWithCornersSelf ℝ ℝ).prod realLine) realModel
        (K.reflectedBoundaryFlow c) (z, 0)) := by
  let _ := K.chartedSpaceBoundaryC1
  let _ : IsManifold realLine 1 (frontier K.carrier) := K.isManifold_one_boundaryC1
  let _ := K.chartedSpaceBoundaryComponentC1 c
  let _ : IsManifold realLine 1 (K.BoundaryComponentType c) :=
    K.isManifold_one_boundaryComponentC1 c
  let productModel := (modelWithCornersSelf ℝ ℝ).prod realLine
  let planeModel := modelWithCornersSelf ℝ (ℝ × ℝ)
  let e := K.boundaryC1Chart z.1
  let F : K.BoundaryComponentType c × ℝ → X := K.reflectedBoundaryFlow c
  let G : K.BoundaryComponentType c × ℝ → ℝ × ℝ :=
    e.toOpenPartialHomeomorph ∘ F
  have hzeroComponent : (0 : ℝ) ∈ Ioo (-K.boundaryComponentCollarRadius c)
      (K.boundaryComponentCollarRadius c) := by
    simpa only [mem_Ioo, neg_lt_zero] using
      And.intro (K.boundaryComponentCollarRadius_pos c)
        (K.boundaryComponentCollarRadius_pos c)
  have hFMD : MDifferentiableAt productModel realModel F (z, 0) :=
    ((K.reflectedBoundaryFlow_contMDiffOn_one c (z, 0)
      ⟨mem_univ z, hzeroComponent⟩).contMDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds
          ⟨mem_univ z, hzeroComponent⟩)).mdifferentiableAt one_ne_zero
  have hzSource : K.boundaryComponentInclusion c z ∈ e.toOpenPartialHomeomorph.source :=
    K.mem_boundaryC1Chart_source z.1
  have heMD : MDifferentiableAt realModel planeModel e.toOpenPartialHomeomorph
      (F (z, 0)) := by
    have h := (e.contMDiffOn_toFun _ hzSource).contMDiffAt
      (e.toOpenPartialHomeomorph.open_source.mem_nhds hzSource)
    simpa only [F, reflectedBoundaryFlow_zero] using h.mdifferentiableAt one_ne_zero
  have hGMD : MDifferentiableAt productModel planeModel G (z, 0) :=
    heMD.comp (z, 0) hFMD
  have hchain : mfderiv productModel planeModel G (z, 0) =
      mfderiv realModel planeModel e.toOpenPartialHomeomorph (F (z, 0)) ∘L
        mfderiv productModel realModel F (z, 0) := by
    exact mfderiv_comp (z, 0) heMD hFMD
  have htan : mfderiv realLine planeModel (fun w => G (w, 0)) z =
      ContinuousLinearMap.inr ℝ ℝ ℝ := by
    have heq : (fun w => G (w, 0)) =
        e.toOpenPartialHomeomorph ∘ K.boundaryComponentInclusion c := by
      funext w
      simp only [G, F, Function.comp_apply, reflectedBoundaryFlow_zero]
    rw [mfderiv_congr heq]
    exact K.boundaryComponentInclusion_chart_mfderiv c z
  let Dt : ℝ →L[ℝ] (ℝ × ℝ) :=
    mfderiv realLine planeModel (fun t => G (z, t)) 0
  have htime : (Dt 1).1 < 0 :=
    K.reflectedBoundaryFlow_chart_time_mfderiv_fst_neg c z
  have hzero : ∀ v, mfderiv productModel realModel F (z, 0) v = 0 → v = 0 := by
    intro v hv
    have hcoordZero : mfderiv productModel planeModel G (z, 0) v = 0 := by
      rw [hchain]
      change mfderiv realModel planeModel e.toOpenPartialHomeomorph (F (z, 0))
        (mfderiv productModel realModel F (z, 0) v) = 0
      rw [hv]
      exact map_zero _
    rw [mfderiv_prod_eq_add_apply hGMD, htan] at hcoordZero
    change ContinuousLinearMap.inr ℝ ℝ ℝ v.1 + Dt v.2 = 0 at hcoordZero
    have hDt : Dt v.2 = v.2 • Dt 1 := by
      rw [← Dt.map_smul]
      simp
    rw [hDt] at hcoordZero
    have hfst : v.2 * (Dt 1).1 = 0 := by
      have h := congrArg Prod.fst hcoordZero
      simpa [smul_eq_mul] using h
    have hv2 : v.2 = 0 :=
      (mul_eq_zero.mp hfst).resolve_right (ne_of_lt htime)
    have hsnd := congrArg Prod.snd hcoordZero
    have hv1 : v.1 = 0 := by
      simpa [hv2] using hsnd
    exact Prod.ext hv1 hv2
  intro v w hvw
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, hvw, sub_self]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The zero-slice differential is a continuous linear equivalence. -/
theorem exists_reflectedBoundaryFlow_mfderivEquiv_at_zero
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) :
    letI := K.chartedSpaceBoundaryC1
    letI := K.chartedSpaceBoundaryComponentC1 c
    ∃ e : TangentSpace ((modelWithCornersSelf ℝ ℝ).prod realLine) (z, (0 : ℝ)) ≃L[ℝ]
        TangentSpace realModel (K.reflectedBoundaryFlow c (z, (0 : ℝ))),
      (e : TangentSpace ((modelWithCornersSelf ℝ ℝ).prod realLine) (z, (0 : ℝ)) →L[ℝ]
        TangentSpace realModel (K.reflectedBoundaryFlow c (z, (0 : ℝ)))) =
        mfderiv ((modelWithCornersSelf ℝ ℝ).prod realLine) realModel
          (K.reflectedBoundaryFlow c) (z, (0 : ℝ)) := by
  let _ := K.chartedSpaceBoundaryC1
  let _ : IsManifold realLine 1 (frontier K.carrier) := K.isManifold_one_boundaryC1
  let _ := K.chartedSpaceBoundaryComponentC1 c
  let _ : IsManifold realLine 1 (K.BoundaryComponentType c) :=
    K.isManifold_one_boundaryComponentC1 c
  let productModel := (modelWithCornersSelf ℝ ℝ).prod realLine
  let D := mfderiv productModel realModel (K.reflectedBoundaryFlow c) (z, (0 : ℝ))
  let _ : FiniteDimensional ℝ (TangentSpace productModel (z, (0 : ℝ))) := by
    change FiniteDimensional ℝ (ℝ × ℝ)
    infer_instance
  let _ : FiniteDimensional ℝ
      (TangentSpace realModel (K.reflectedBoundaryFlow c (z, (0 : ℝ)))) := by
    change FiniteDimensional ℝ ℂ
    infer_instance
  have hinj : Function.Injective D :=
    K.reflectedBoundaryFlow_mfderiv_injective_at_zero c z
  have hdim : Module.finrank ℝ (TangentSpace productModel (z, (0 : ℝ))) =
      Module.finrank ℝ
        (TangentSpace realModel (K.reflectedBoundaryFlow c (z, (0 : ℝ)))) := by
    change Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ
    rw [Module.finrank_prod, Complex.finrank_real_complex]
    simp
  have hsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  let e := (LinearEquiv.ofBijective D.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  refine ⟨e, ?_⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The inverse-function theorem turns the transverse zero-slice derivative into a local
diffeomorphism of the reflected flow. -/
theorem reflectedBoundaryFlow_isLocalDiffeomorphAt_zero
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) :
    letI := K.chartedSpaceBoundaryC1
    letI := K.chartedSpaceBoundaryComponentC1 c
    IsLocalDiffeomorphAt ((modelWithCornersSelf ℝ ℝ).prod realLine) realModel 1
      (K.reflectedBoundaryFlow c) (z, (0 : ℝ)) := by
  let _ := K.chartedSpaceBoundaryC1
  let _ : IsManifold realLine 1 (frontier K.carrier) := K.isManifold_one_boundaryC1
  let _ := K.chartedSpaceBoundaryComponentC1 c
  let _ : IsManifold realLine 1 (K.BoundaryComponentType c) :=
    K.isManifold_one_boundaryComponentC1 c
  let s : Set (K.BoundaryComponentType c × ℝ) :=
    univ ×ˢ Ioo (-K.boundaryComponentCollarRadius c)
      (K.boundaryComponentCollarRadius c)
  have hzero : (z, (0 : ℝ)) ∈ s := by
    exact ⟨mem_univ z, by
      simpa only [mem_Ioo, neg_lt_zero] using
        And.intro (K.boundaryComponentCollarRadius_pos c)
          (K.boundaryComponentCollarRadius_pos c)⟩
  obtain ⟨e, he⟩ := K.exists_reflectedBoundaryFlow_mfderivEquiv_at_zero c z
  exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq
    (s := s) (K.reflectedBoundaryFlow_contMDiffOn_one c)
    (isOpen_univ.prod isOpen_Ioo) hzero le_rfl (e := e) he

/-- A product neighborhood of a zero-slice point on which the reflected flow agrees with an
open partial homeomorphism. -/
structure BoundaryOpenBox (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) where
  localHomeomorph : OpenPartialHomeomorph (K.BoundaryComponentType c × ℝ) X
  eqOn : EqOn (K.reflectedBoundaryFlow c) localHomeomorph localHomeomorph.source
  base : Set (K.BoundaryComponentType c)
  isOpen_base : IsOpen base
  center_mem_base : z ∈ base
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt_component : radius < K.boundaryComponentCollarRadius c
  product_subset_source :
    base ×ˢ Ioo (-radius) radius ⊆ localHomeomorph.source

theorem exists_boundaryOpenBox (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) : Nonempty (BoundaryOpenBox K c z) := by
  let _ := K.chartedSpaceBoundaryC1
  let _ : IsManifold realLine 1 (frontier K.carrier) := K.isManifold_one_boundaryC1
  let _ := K.chartedSpaceBoundaryComponentC1 c
  let _ : IsManifold realLine 1 (K.BoundaryComponentType c) :=
    K.isManifold_one_boundaryComponentC1 c
  obtain ⟨Φ, hzΦ, heq⟩ := K.reflectedBoundaryFlow_isLocalDiffeomorphAt_zero c z
  have hsource : Φ.source ∈ 𝓝 (z, (0 : ℝ)) := Φ.open_source.mem_nhds hzΦ
  obtain ⟨V, hV, T, hT, hVT⟩ := mem_nhds_prod_iff.mp hsource
  have hzeroComponent : (0 : ℝ) ∈ Ioo (-K.boundaryComponentCollarRadius c)
      (K.boundaryComponentCollarRadius c) := by
    simpa only [mem_Ioo, neg_lt_zero] using
      And.intro (K.boundaryComponentCollarRadius_pos c)
        (K.boundaryComponentCollarRadius_pos c)
  have htimeNhds : T ∩ Ioo (-K.boundaryComponentCollarRadius c)
      (K.boundaryComponentCollarRadius c) ∈ 𝓝 (0 : ℝ) :=
    Filter.inter_mem hT (Ioo_mem_nhds hzeroComponent.1 hzeroComponent.2)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp htimeNhds
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hrδ : r < δ := half_lt_self hδ
  have hrBall : r ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    simpa only [sub_zero, abs_of_pos hr] using hrδ
  have hrComponent : r < K.boundaryComponentCollarRadius c :=
    (hδsub hrBall).2.2
  refine ⟨{
    localHomeomorph := Φ.toOpenPartialHomeomorph
    eqOn := heq
    base := interior V
    isOpen_base := isOpen_interior
    center_mem_base := mem_interior_iff_mem_nhds.mpr hV
    radius := r
    radius_pos := hr
    radius_lt_component := hrComponent
    product_subset_source := ?_ }⟩
  rintro ⟨w, t⟩ ⟨hw, ht⟩
  have htBall : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    have habs : |t| < r := abs_lt.mpr ht
    simpa only [sub_zero] using habs.trans hrδ
  exact hVT ⟨interior_subset hw, (hδsub htBall).1⟩

noncomputable def boundaryOpenBoxAt (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) : BoundaryOpenBox K c z :=
  Classical.choice (K.exists_boundaryOpenBox c z)

theorem exists_finite_boundaryOpenBox_cover (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ∃ s : Finset (K.BoundaryComponentType c),
      (univ : Set (K.BoundaryComponentType c)) ⊆
        ⋃ z ∈ s, (K.boundaryOpenBoxAt c z).base := by
  let U : K.BoundaryComponentType c → Set (K.BoundaryComponentType c) :=
    fun z => (K.boundaryOpenBoxAt c z).base
  have hUopen : ∀ z, IsOpen (U z) := fun z => (K.boundaryOpenBoxAt c z).isOpen_base
  have hcover : (univ : Set (K.BoundaryComponentType c)) ⊆ ⋃ z, U z := by
    intro z _hz
    exact mem_iUnion.mpr ⟨z, (K.boundaryOpenBoxAt c z).center_mem_base⟩
  exact isCompact_univ.elim_finite_subcover U hUopen hcover

noncomputable def boundaryOpenBoxCenters (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    Finset (K.BoundaryComponentType c) :=
  Classical.choose (K.exists_finite_boundaryOpenBox_cover c)

theorem boundaryOpenBoxCenters_cover (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    (univ : Set (K.BoundaryComponentType c)) ⊆
      ⋃ z ∈ K.boundaryOpenBoxCenters c, (K.boundaryOpenBoxAt c z).base :=
  Classical.choose_spec (K.exists_finite_boundaryOpenBox_cover c)

theorem boundaryOpenBoxCenters_nonempty (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    (K.boundaryOpenBoxCenters c).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  let z : K.BoundaryComponentType c := Classical.choice inferInstance
  have hz := K.boundaryOpenBoxCenters_cover c (show z ∈ (univ : Set _) by simp)
  simp [hne] at hz

/-- Half the minimum inverse-function box radius over a finite component cover. -/
noncomputable def boundaryOpenRadius (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) : ℝ :=
  (K.boundaryOpenBoxCenters c).inf' (K.boundaryOpenBoxCenters_nonempty c)
    (fun z => (K.boundaryOpenBoxAt c z).radius) / 2

theorem boundaryOpenRadius_pos (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) : 0 < K.boundaryOpenRadius c := by
  rw [boundaryOpenRadius]
  apply half_pos
  rw [Finset.lt_inf'_iff]
  intro z hz
  exact (K.boundaryOpenBoxAt c z).radius_pos

theorem boundaryOpenRadius_lt_box (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    {z : K.BoundaryComponentType c} (hz : z ∈ K.boundaryOpenBoxCenters c) :
    K.boundaryOpenRadius c < (K.boundaryOpenBoxAt c z).radius := by
  calc
    K.boundaryOpenRadius c ≤ (K.boundaryOpenBoxAt c z).radius / 2 := by
      exact div_le_div_of_nonneg_right (Finset.inf'_le _ hz) zero_le_two
    _ < (K.boundaryOpenBoxAt c z).radius :=
      half_lt_self (K.boundaryOpenBoxAt c z).radius_pos

theorem exists_boundaryOpenBoxCenter (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (w : K.BoundaryComponentType c) :
    ∃ z ∈ K.boundaryOpenBoxCenters c, w ∈ (K.boundaryOpenBoxAt c z).base := by
  have hw := K.boundaryOpenBoxCenters_cover c (show w ∈ (univ : Set _) by simp)
  rw [mem_iUnion] at hw
  obtain ⟨z, hz⟩ := hw
  rw [mem_iUnion] at hz
  exact ⟨z, hz.1, hz.2⟩

/-- A common radius which lies inside both the globally embedded flow band and every local
inverse-function neighborhood selected over the compact boundary component. -/
noncomputable def openEmbeddingCollarRadius (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) : ℝ :=
  min (K.globalBoundaryCollarRadius c) (K.boundaryOpenRadius c) / 2

theorem openEmbeddingCollarRadius_pos (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    0 < K.openEmbeddingCollarRadius c := by
  apply half_pos
  rw [lt_min_iff]
  exact ⟨K.globalBoundaryCollarRadius_pos c, K.boundaryOpenRadius_pos c⟩

theorem openEmbeddingCollarRadius_lt_global (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    K.openEmbeddingCollarRadius c < K.globalBoundaryCollarRadius c := by
  calc
    K.openEmbeddingCollarRadius c ≤ K.globalBoundaryCollarRadius c / 2 := by
      exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    _ < K.globalBoundaryCollarRadius c :=
      half_lt_self (K.globalBoundaryCollarRadius_pos c)

theorem openEmbeddingCollarRadius_lt_openRadius (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    K.openEmbeddingCollarRadius c < K.boundaryOpenRadius c := by
  calc
    K.openEmbeddingCollarRadius c ≤ K.boundaryOpenRadius c / 2 := by
      exact div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    _ < K.boundaryOpenRadius c := half_lt_self (K.boundaryOpenRadius_pos c)

def openEmbeddingCollarSet (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    Set (K.BoundaryComponentType c × ℝ) :=
  univ ×ˢ Ioo (-K.openEmbeddingCollarRadius c) (K.openEmbeddingCollarRadius c)

noncomputable def openEmbeddingCollarOpens (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    Opens (K.BoundaryComponentType c × ℝ) :=
  ⟨K.openEmbeddingCollarSet c, isOpen_univ.prod isOpen_Ioo⟩

abbrev OpenEmbeddingCollarDomain (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) := K.openEmbeddingCollarOpens c

theorem reflectedBoundaryFlow_isLocalHomeomorphOn_openEmbeddingCollar
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    IsLocalHomeomorphOn (K.reflectedBoundaryFlow c) (K.openEmbeddingCollarSet c) := by
  apply IsLocalHomeomorphOn.mk
  rintro ⟨w, t⟩ hwt
  obtain ⟨z, hz, hw⟩ := K.exists_boundaryOpenBoxCenter c w
  let B := K.boundaryOpenBoxAt c z
  have hr : K.openEmbeddingCollarRadius c < B.radius :=
    (K.openEmbeddingCollarRadius_lt_openRadius c).trans
      (K.boundaryOpenRadius_lt_box c hz)
  have ht : t ∈ Ioo (-B.radius) B.radius := by
    exact ⟨(neg_lt_neg hr).trans hwt.2.1, hwt.2.2.trans hr⟩
  have hsource : (w, t) ∈ B.localHomeomorph.source :=
    B.product_subset_source ⟨hw, ht⟩
  exact ⟨B.localHomeomorph, hsource, B.eqOn⟩

noncomputable def boundaryComponentOpenCollarMap (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    K.OpenEmbeddingCollarDomain c → X := fun q => K.reflectedBoundaryFlow c q.1

theorem boundaryComponentOpenCollarMap_isLocalHomeomorph
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    IsLocalHomeomorph (K.boundaryComponentOpenCollarMap c) := by
  let U := K.openEmbeddingCollarOpens c
  have hsub : IsLocalHomeomorph (Subtype.val : U → K.BoundaryComponentType c × ℝ) :=
    U.2.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hF := K.reflectedBoundaryFlow_isLocalHomeomorphOn_openEmbeddingCollar c
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  change IsLocalHomeomorphOn
    (K.reflectedBoundaryFlow c ∘ (Subtype.val : U → K.BoundaryComponentType c × ℝ)) univ
  exact hF.comp hsub.isLocalHomeomorphOn fun q _hq => q.2

theorem boundaryComponentOpenCollarMap_injective
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    Function.Injective (K.boundaryComponentOpenCollarMap c) := by
  intro q₁ q₂ heq
  have hr := (K.openEmbeddingCollarRadius_lt_global c).trans
    (K.globalBoundaryCollarRadius_lt_componentRadius c)
  apply Subtype.ext
  apply K.reflectedBoundaryFlow_injectiveOn c
  · exact ⟨mem_univ q₁.1.1, ⟨
      (neg_lt_neg hr).trans q₁.2.2.1, q₁.2.2.2.trans hr⟩⟩
  · exact ⟨mem_univ q₂.1.1, ⟨
      (neg_lt_neg hr).trans q₂.2.2.1, q₂.2.2.2.trans hr⟩⟩
  exact heq

/-- The uniformly shrunken component flow is an open embedding into the ambient surface. -/
theorem boundaryComponentOpenCollarMap_isOpenEmbedding
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    IsOpenEmbedding (K.boundaryComponentOpenCollarMap c) :=
  (K.boundaryComponentOpenCollarMap_isLocalHomeomorph c).isOpenEmbedding_of_injective
    (K.boundaryComponentOpenCollarMap_injective c)

theorem boundaryComponentOpenCollarMap_contMDiff
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ContMDiff ((modelWithCornersSelf ℝ ℝ).prod realLine) realModel 1
      (K.boundaryComponentOpenCollarMap c) := by
  let _ : IsManifold realLine 1 (K.BoundaryComponentType c) :=
    K.isManifold_one_boundaryComponentC1 c
  intro q
  have hr := (K.openEmbeddingCollarRadius_lt_global c).trans
    (K.globalBoundaryCollarRadius_lt_componentRadius c)
  have hband : q.1 ∈ univ ×ˢ Ioo (-K.boundaryComponentCollarRadius c)
      (K.boundaryComponentCollarRadius c) :=
    ⟨mem_univ q.1.1, ⟨(neg_lt_neg hr).trans q.2.2.1, q.2.2.2.trans hr⟩⟩
  have hamb : ContMDiffAt ((modelWithCornersSelf ℝ ℝ).prod realLine)
      realModel 1 (K.reflectedBoundaryFlow c) q.1 :=
    (K.reflectedBoundaryFlow_contMDiffOn_one c q.1 hband).contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds hband)
  exact hamb.comp q (contMDiff_subtype_val q)

theorem boundaryComponentOpenCollarMap_zero
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c)
    (hz : (z, (0 : ℝ)) ∈ K.openEmbeddingCollarSet c) :
    K.boundaryComponentOpenCollarMap c ⟨(z, 0), hz⟩ =
      K.boundaryComponentInclusion c z :=
  K.reflectedBoundaryFlow_zero c z

theorem boundaryComponentOpenCollarMap_mem_interior_of_neg
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (q : K.OpenEmbeddingCollarDomain c) (hneg : q.1.2 < 0) :
    K.boundaryComponentOpenCollarMap c q ∈ interior K.carrier := by
  apply K.reflectedBoundaryFlow_mem_interior_of_neg c q.1.1
  exact ⟨
    (neg_lt_neg ((K.openEmbeddingCollarRadius_lt_global c).trans
      (K.globalBoundaryCollarRadius_lt_componentRadius c))).trans q.2.2.1,
    hneg⟩

theorem boundaryComponentOpenCollarMap_not_mem_carrier_of_pos
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (q : K.OpenEmbeddingCollarDomain c) (hpos : 0 < q.1.2) :
    K.boundaryComponentOpenCollarMap c q ∉ K.carrier := by
  apply K.reflectedBoundaryFlow_not_mem_carrier_of_pos c q.1.1
  exact ⟨hpos, q.2.2.2.trans
    ((K.openEmbeddingCollarRadius_lt_global c).trans
      (K.globalBoundaryCollarRadius_lt_componentRadius c))⟩

/-- A componentwise ambient `C¹` collar with the accepted orientation. -/
structure BoundaryComponentGlobalCollar (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) where
  radius : ℝ
  radius_pos : 0 < radius
  collarSet : Opens (K.BoundaryComponentType c × ℝ)
  collarSet_eq : (collarSet : Set _) =
    (univ : Set (K.BoundaryComponentType c)) ×ˢ Ioo (-radius) radius
  toFun : collarSet → X
  contMDiff_toFun : ContMDiff
    ((modelWithCornersSelf ℝ ℝ).prod realLine) realModel 1 toFun
  isOpenEmbedding_toFun : IsOpenEmbedding toFun
  zero : ∀ (z : K.BoundaryComponentType c) (hz : (z, 0) ∈ collarSet),
    toFun ⟨(z, 0), hz⟩ = K.boundaryComponentInclusion c z
  inside_of_neg : ∀ q : collarSet, q.1.2 < 0 →
    toFun q ∈ interior K.carrier
  outside_of_pos : ∀ q : collarSet, 0 < q.1.2 →
    toFun q ∉ K.carrier

noncomputable def boundaryComponentGlobalCollar
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    BoundaryComponentGlobalCollar K c where
  radius := K.openEmbeddingCollarRadius c
  radius_pos := K.openEmbeddingCollarRadius_pos c
  collarSet := K.openEmbeddingCollarOpens c
  collarSet_eq := rfl
  toFun := K.boundaryComponentOpenCollarMap c
  contMDiff_toFun := K.boundaryComponentOpenCollarMap_contMDiff c
  isOpenEmbedding_toFun := K.boundaryComponentOpenCollarMap_isOpenEmbedding c
  zero := K.boundaryComponentOpenCollarMap_zero c
  inside_of_neg := K.boundaryComponentOpenCollarMap_mem_interior_of_neg c
  outside_of_pos := K.boundaryComponentOpenCollarMap_not_mem_carrier_of_pos c

end AmbientC1CompactSurface

end

end Submission
