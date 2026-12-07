import Submission.Obl.Weinstein__hessianSpectralWindows
import Submission.Lib.HilbertGraphRange

/-! # The scalar Sobolev graph on the compact framed manifold -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_open box_ball box_in_double)
open VariationHilbert HessianGradient Filter MeasureTheory Set Function UniformSpace
open scoped Manifold ContDiff Topology
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {a : OneForm I (M := M)} {c : BoxCover I M}

/-- A scalar field with zero frame gradient is constant on every connected component. -/
theorem constant_of_zero_frame_gradient [PreconnectedSpace M] (f : Frame I M) (c : BoxCover I M)
    {z : M → ℝ} (hz : ContMDiff I 𝓘(ℝ) ∞ z) (hg : ∀ x j, f.deriv j z x = 0) :
    ∃ t : ℝ, z = Function.const M t := by
  have hdz (x : M) : mvfderiv I z x = 0 := by
    ext1 v
    rw [← f.expand x v,map_sum]
    simp only [map_smul,show ∀ j, mvfderiv I z x (f.vec j x) = 0 from hg x,smul_zero,Finset.sum_const_zero]
    rfl
  apply IsLocallyConstant.exists_eq_const
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  obtain ⟨i,p,hp,rfl⟩ := c.covers x
  let e := c.chart i
  have hop : IsOpen (e '' box) := e.isOpen_image_of_subset_source box_open
    (fun y hy => (c.smooth i y (box_in_double hy)).1)
  filter_upwards [hop.mem_nhds (mem_image_of_mem e hp)] with y hy
  obtain ⟨q,hq,rfl⟩ := hy
  have hd (k : BoxSpace) (hk : k ∈ box) : HasFDerivAt (z ∘ e) (0 : BoxSpace →L[ℝ] ℝ) k := by
    have he := ((c.smooth i k (box_in_double hk)).2.1.mdifferentiableAt (by simp)).hasMFDerivAt
    have hh := (hz.mdifferentiable (by simp) (e k)).hasMFDerivAt.comp k he
    have hd₀ : mfderiv I 𝓘(ℝ,ℝ) z (e k) = 0 := hdz (e k)
    rw [hd₀] at hh
    rw [ContinuousLinearMap.zero_comp] at hh
    exact hh.hasFDerivAt
  have hc : Convex ℝ box := box_ball ▸ convex_ball .. 
  exact hc.is_const_of_fderivWithin_eq_zero (fun k hk => (hd k hk).differentiableAt.differentiableWithinAt)
    (fun k hk => (hd k hk).hasFDerivWithinAt.fderivWithin (box_open.uniqueDiffWithinAt hk)) hq hp

variable [FiniteDimensional ℝ E] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M]
  (g : Background a c) {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)

/-- Off-scalar projection of a physical fiber. -/
def nonscalar : Fiber →L[ℝ] ((Fin 3 → ℝ) × Spinor) :=
  (formPart.prod spinPart).comp fiberEquiv.symm.toContinuousLinearMap

private theorem nonscalar_apply (v : Variation) : nonscalar (fiberEquiv v) = (v.1,v.2.1) := by
  simp [nonscalar]

local notation "A" => operator g hu 0 0

/-- Physical L² realization of the unperturbed graph. -/
def graphField : GraphHilbert.Space A →L[ℝ] SectionL2 g :=
  (physicalEquiv g).toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.inclusion A)

private def nonscalarField : GraphHilbert.Space A →L[ℝ] Lp ((Fin 3 → ℝ) × Spinor) 2 g.vol :=
  (nonscalar.compLpL 2 g.vol).comp (graphField g hu)

/-- Scalar H¹ fields, as a closed subspace of the unperturbed Hessian graph. -/
def scalarGraph : Submodule ℝ (GraphHilbert.Space A) := (nonscalarField g hu).ker

theorem scalarGraph_complete : CompleteSpace (scalarGraph g hu) :=
  (nonscalarField g hu).isClosed_ker.completeSpace_coe

def scalarValue : (scalarGraph g hu) →L[ℝ] SectionL2 g :=
  (graphField g hu).comp (scalarGraph g hu).subtypeL

/-- Almost every fiber of a scalar graph value has only its scalar row. -/
theorem scalarValue_ae (w : scalarGraph g hu) :
    ∀ᵐ x ∂g.vol, scalarValue g hu w x =
      fiberEquiv (0,0,(fiberEquiv.symm (scalarValue g hu w x)).2.2) := by
  let v := graphField g hu w.val
  have h : nonscalar.compLpL 2 g.vol v = 0 := w.property
  have hns := nonscalar.coeFn_compLpL v
  rw [h] at hns
  filter_upwards [hns, Lp.coeFn_zero ((Fin 3 → ℝ) × Spinor) 2 g.vol] with x hx h₀
  rw [h₀] at hx
  let z := fiberEquiv.symm (v x)
  have hz : ((0,0) : (Fin 3 → ℝ) × Spinor) = (z.1,z.2.1) := hx
  have hform : z.1 = 0 := congrArg (Prod.fst (α := Fin 3 → ℝ) (β := Spinor)) hz.symm
  have hspin : z.2.1 = 0 := congrArg (Prod.snd (α := Fin 3 → ℝ) (β := Spinor)) hz.symm
  change v x = fiberEquiv (0,0,z.2.2)
  exact (fiberEquiv.apply_symm_apply _).symm.trans (congrArg fiberEquiv (Prod.ext hform (Prod.ext hspin rfl)))

/-- The graph action on a smooth scalar is its negative gradient in the form row. -/
def scalarAction : (scalarGraph g hu) →L[ℝ] SectionL2 g :=
  (physicalEquiv g).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((GraphHilbert.action A).comp (scalarGraph g hu).subtypeL)

theorem scalarGraph_inner (x y : scalarGraph g hu) : inner ℝ x y =
    inner ℝ (scalarValue g hu x) (scalarValue g hu y) +
    inner ℝ (scalarAction g hu x) (scalarAction g hu y) := by
  change inner ℝ (x : GraphHilbert.Space A) y =
    inner ℝ (physicalEquiv g (GraphHilbert.inclusion A x)) (physicalEquiv g (GraphHilbert.inclusion A y)) +
    inner ℝ (physicalEquiv g (GraphHilbert.action A x)) (physicalEquiv g (GraphHilbert.action A y))
  simp only [LinearIsometryEquiv.inner_map_map,GraphHilbert.completed_inner]

theorem scalarValue_compact [I.Boundaryless] : IsCompactOperator (scalarValue g hu) :=
  ((hessian_graph_inclusion_compact g hu 0 0).clm_comp
    (physicalEquiv g).toContinuousLinearEquiv.toContinuousLinearMap).comp_clm (scalarGraph g hu).subtypeL

theorem graphField_test (d : Domain g) :
    graphField g hu (GraphHilbert.testGraph A d) = smoothAsLp g d := by
  change physicalEquiv g (GraphHilbert.inclusion A (GraphHilbert.testGraph A d)) = _
  rw [GraphHilbert.inclusion_testGraph,physicalEquiv_coe]

private theorem nonscalar_test (d : Domain g) :
    (fun x => nonscalarField g hu (GraphHilbert.testGraph A d) x) =ᵐ[g.vol]
      fun x => ((field g d x).1,(field g d x).2.1) := by
  change ⇑(nonscalar.compLpL 2 g.vol (graphField g hu (GraphHilbert.testGraph A d))) =ᵐ[g.vol] _
  rw [graphField_test]
  filter_upwards [nonscalar.coeFn_compLpL (smoothAsLp g d),smoothAsLp_ae g d] with x h₁ h₂
  rw [h₁,h₂,nonscalar_apply]

/-- Smooth scalars give elements of the scalar graph with the prescribed physical value. -/
def scalarTest {z : M → ℝ} (hz : ContMDiff I 𝓘(ℝ) ∞ z) : scalarGraph g hu :=
  let d := ofSmooth g (v := fun x => (0,0,z x)) (contMDiff_const.prodMk_space (contMDiff_const.prodMk_space hz))
  ⟨GraphHilbert.testGraph A d, by
    apply Lp.ext
    exact (nonscalar_test g hu d).trans (Lp.coeFn_zero ..).symm⟩

omit [FiniteDimensional ℝ E] [CompactSpace M] [BorelSpace M] [T2Space M] in
theorem scalar_hessian (z : M → ℝ) (x : M) :
    hessian g 0 u 0 (fun y => ((0 : Fin 3 → ℝ),(0 : Spinor),z y)) x =
      (fun j => -g.frame.deriv j z x,0,0) := by
  have hd {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (j) :
      g.frame.deriv j (fun _ : M => (0:V)) x = 0 := by simp [Frame.deriv,mfderiv_const]; rfl
  have hcl (j) : cliff j 0 = 0 := (Submission.Lib.SpinorFrame.cliffL_apply j 0).symm.trans (map_zero _)
  simp [hessian,Frame.curl,Frame.divergence,Frame.dirac,realPair,hcl,hd]

theorem scalarTest_value {z : M → ℝ} (hz : ContMDiff I 𝓘(ℝ) ∞ z) :
    (fun x => scalarValue g hu (scalarTest g hu hz) x) =ᵐ[g.vol] fun x => fiberEquiv (0,0,z x) := by
  let d := ofSmooth g (v := fun x => (0,0,z x)) (contMDiff_const.prodMk_space (contMDiff_const.prodMk_space hz))
  change (fun x => graphField g hu (GraphHilbert.testGraph A d) x) =ᵐ[g.vol] _
  rw [graphField_test]
  exact smoothAsLp_ae g d

theorem scalarTest_action {z : M → ℝ} (hz : ContMDiff I 𝓘(ℝ) ∞ z) :
    (fun x => scalarAction g hu (scalarTest g hu hz) x) =ᵐ[g.vol]
      fun x => fiberEquiv (fun j => -g.frame.deriv j z x,0,0) := by
  let d := ofSmooth g (v := fun x => (0,0,z x)) (contMDiff_const.prodMk_space (contMDiff_const.prodMk_space hz))
  change (fun x => physicalEquiv g (GraphHilbert.action A (GraphHilbert.testGraph A d)) x) =ᵐ[g.vol] _
  rw [GraphHilbert.action_testGraph,physicalEquiv_coe]
  filter_upwards [smoothAsLp_ae g (A d)] with x hx
  exact hx.trans (congrArg fiberEquiv (scalar_hessian g (u := u) z x))

/-- The gauge period as a constant element of the scalar graph. -/
def anglePeriod : scalarGraph g hu := scalarTest g hu (contMDiff_const (c := 2*Real.pi))

theorem anglePeriod_action : scalarAction g hu (anglePeriod g hu) = 0 := by
  apply Lp.ext
  have h := scalarTest_action g hu (contMDiff_const (c := 2*Real.pi))
  filter_upwards [h,Lp.coeFn_zero Fiber 2 g.vol] with x hx hx₀
  rw [hx₀]
  have hd (j) : g.frame.deriv j (fun _ : M => 2*Real.pi) x = 0 := by
    simp [Frame.deriv, mfderiv_const]; rfl
  simpa only [anglePeriod,Pi.zero_apply,hd, neg_zero, show ((fun _ : Fin 3 => (0:ℝ)),(0:Spinor),(0:ℝ)) = (0:Variation) from rfl,
    map_zero] using hx

/-- Every scalar graph field whose gradient vanishes is a multiple of the
constant period. Weak zero-mode regularity first supplies a smooth section. -/
theorem scalarAction_kernel [ConnectedSpace M] [I.Boundaryless] (x : scalarGraph g hu)
    (ha : scalarAction g hu x = 0) : ∃ t : ℝ, t • anglePeriod g hu = x := by
  let : g.vol.IsOpenPosMeasure := framed_volume_open_pos g
  let x' : GraphHilbert.Space A := x
  have ha' : GraphHilbert.action A x' = 0 := by
    apply (physicalEquiv g).injective
    exact ha.trans (map_zero _).symm
  have hweak : GraphHilbert.WeakFirst A 0 (GraphHilbert.inclusion A x') := by
    intro d
    rw [zero_mul,← GraphHilbert.action_testGraph A d,← GraphHilbert.green A (operator_symmetric g hu 0 0),ha',inner_zero_left]
  obtain ⟨f,hf,hs⟩ := weakEigen_smooth_rep g 0 u 0 0 hu ((weakFirst_iff g hu 0 0 0 _).mp hweak)
  let d := ofSmooth g hf
  have eqv : (d : L2 g) = GraphHilbert.inclusion A x' := by
    apply (physicalEquiv g).injective
    rw [physicalEquiv_coe]
    exact Lp.ext ((smoothAsLp_ae g d).trans hs.symm)
  have eqx : GraphHilbert.testGraph A d = x' :=
    GraphHilbert.inclusion_injective A (operator_symmetric g hu 0 0) ((GraphHilbert.inclusion_testGraph A d).trans eqv)
  have ha₀ : (A d : L2 g) = 0 := by rw [← GraphHilbert.action_testGraph,eqx,ha']
  have had : A d = 0 := Completion.coe_injective _ ha₀
  have hns := (nonscalar_test g hu d).symm
  have hx : nonscalarField g hu x' = 0 := x.property
  rw [eqx,hx] at hns
  have hns₀ := hns.trans (Lp.coeFn_zero ..)
  let z := fun y => (field g d y).2.2
  have hz : ContMDiff I 𝓘(ℝ) ∞ z := gaugePart.contDiff.contMDiff.comp (field_smooth g d)
  have hpair := Measure.eq_of_ae_eq hns₀ ((formPart.prod spinPart).continuous.comp (field_smooth g d).continuous) continuous_zero
  have hfield : field g d = fun y => (0,0,z y) := by
    funext y
    have hn : ((field g d y).1,(field g d y).2.1) = 0 := congrFun hpair y
    have hform : (field g d y).1 = 0 := congrArg (Prod.fst (α := Fin 3 → ℝ) (β := Spinor)) hn
    have hspin : (field g d y).2.1 = 0 := congrArg (Prod.snd (α := Fin 3 → ℝ) (β := Spinor)) hn
    exact Prod.ext hform (Prod.ext hspin rfl)
  have hd (y j) : g.frame.deriv j z y = 0 := by
    have hy := congrFun (congrArg (field g) had) y
    rw [operator_field,hfield,scalar_hessian,map_zero] at hy
    have hj : -g.frame.deriv j z y = 0 := congrArg (fun b : Variation => b.1 j) hy
    simpa only [neg_eq_zero] using hj
  obtain ⟨t,hzconst⟩ := constant_of_zero_frame_gradient g.frame c hz hd
  refine ⟨t/(2*Real.pi),Subtype.ext ?_⟩
  change (t/(2*Real.pi)) • GraphHilbert.testGraph A _ = x'
  rw [← eqx,← map_smul]
  apply congrArg (GraphHilbert.testGraph A)
  apply field_injective
  rw [map_smul,hfield,hzconst]
  funext y
  change (t / (2*Real.pi)) • ((0 : Fin 3 → ℝ),(0 : Spinor),2*Real.pi) = (0,0,t)
  simp [div_mul_cancel₀ _ (ne_of_gt (by positivity) : 2*Real.pi ≠ 0)]

end Submission.Obl.Weinstein__irreducibleActionHalfArcs
