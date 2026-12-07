-- Adapted from this LOT tree, o027/x0053 at e231066, GraphCurve.lean.
-- Adapted from this LOT tree, o008/x0017 at 141762c, AnalyticKernelCurve.lean
-- and the fixed-perturbation parts of ParameterColumn.lean and MonopoleResidual.lean.
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphDegree
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.SliceJacobian
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.SliceDerivative
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! # The analytic graph curve at a parameter-regular physical monopole -/

noncomputable section

namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphCurve

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleCurve Submission.Lib.MonopoleCoulomb Submission.Lib.HilbertGraphRange
open Submission.Obl.Weinstein__hessianSpectralWindows VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
  (graphAction hessian_fredholm smooth_cokernel couplingColumn couplingColumn_pair parameterOperator
    monopoleResidual monopoleResidual_zero monopoleResidual_analytic monopoleResidual_derivative
    residual_hasFDerivAt stateDerivative stateDerivative_orthogonal displacement_smooth displacement
    sliceResidual sliceResidual_displacement monopoleResidual_test testGraph_norm_sq)
open Set Function Filter MeasureTheory UniformSpace
open scoped ContDiff Manifold Topology VariationHilbert GraphHilbert RealInnerProductSpace

section Submersion

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A real linear coordinate on the one-dimensional kernel completes the
submersion derivative to an isomorphism. -/
theorem coordinate (T : X →L[ℝ] Y) (hFred : T.IsFredholm) (onto : Surjective T)
    (dim : Module.finrank ℝ T.ker = 1) :
    ∃ l : X →L[ℝ] ℝ, ∃ e : X ≃L[ℝ] Y × ℝ, e.toContinuousLinearMap = T.prod l := by
  let : FiniteDimensional ℝ T.ker := hFred.finite_ker
  let j : T.ker ≃L[ℝ] ℝ := (LinearEquiv.ofFinrankEq _ _ (dim.trans (Module.finrank_self ℝ).symm)).toContinuousLinearEquiv
  obtain ⟨p,hp⟩ := hFred.closedComplemented_ker
  let l := j.toContinuousLinearMap.comp p
  let D := T.prod l
  have lp (z : T.ker) : l z = j z := congrArg j (hp z)
  have inj : Injective D := (LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr (by
    intro x hx
    change D x = 0 at hx
    have ht : T x = 0 := congrArg Prod.fst hx
    let z : T.ker := ⟨x,ht⟩
    have hl : l z = 0 := congrArg Prod.snd hx
    rw [lp] at hl
    have hz : z = 0 := j.injective (hl.trans j.map_zero.symm)
    exact congrArg Subtype.val hz)) : Injective D.toLinearMap)
  have surj : Surjective D := by
    rintro ⟨y,s⟩
    obtain ⟨x,hx⟩ := onto y
    let z := j.symm (s-l x)
    refine ⟨x+z,Prod.ext ?_ ?_⟩
    · change T (x+(z:X)) = y
      rw [map_add,show T (z:X) = 0 from z.property,add_zero,hx]
    · change l (x+(z:X)) = s
      rw [map_add,lp,j.apply_symm_apply,add_sub_cancel]
  exact ⟨l,ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr surj),rfl⟩

/-- A scalar parameter and its linear coordinate describe all nearby points
of the level set of an analytic map with surjective index-one derivative. -/
theorem analytic_curve {F : X → Y} (hz : F 0 = 0) (hF : AnalyticAt ℝ F 0)
    {T : X →L[ℝ] Y} (hD : HasFDerivAt F T 0) (hFred : T.IsFredholm) (onto : Surjective T)
    (dim : Module.finrank ℝ T.ker = 1) :
    ∃ (l : X →L[ℝ] ℝ) (γ : ℝ → X), γ 0 = 0 ∧ AnalyticAt ℝ γ 0 ∧
      (∀ᶠ s in 𝓝 0, F (γ s) = 0 ∧ l (γ s) = s) ∧
      (∀ᶠ x in 𝓝 (0 : X), Surjective (fderiv ℝ F x)) ∧
      ∀ᶠ x in 𝓝 0, F x = 0 → γ (l x) = x := by
  obtain ⟨l,e,he⟩ := coordinate T hFred onto dim
  let G := fun x => (F x,l x)
  have hG : AnalyticAt ℝ G 0 := hF.prod (l.analyticAt _)
  have dG : HasFDerivAt G e.toContinuousLinearMap 0 := he ▸ hD.prodMk (l.hasFDerivAt)
  have hstr : HasStrictFDerivAt G e.toContinuousLinearMap 0 := by
    simpa only [dG.fderiv] using hG.hasStrictFDerivAt
  have hsurj : ∀ᶠ x in 𝓝 (0 : X), Surjective (fderiv ℝ F x) := by
    have hi : (fderiv ℝ G 0).IsInvertible := ⟨e, dG.fderiv.symm⟩
    have hc := (hG.contDiffAt (n := ω)).continuousAt_fderiv (by simp)
    filter_upwards [hc.eventually hi.eventually_nhds, hF.eventually_analyticAt] with x hx hFx
    intro y
    obtain ⟨e',he'⟩ := hx
    have hd' : fderiv ℝ G x = (fderiv ℝ F x).prod l :=
      (hFx.differentiableAt.hasFDerivAt.prodMk l.hasFDerivAt).fderiv
    obtain ⟨a,ha⟩ := e'.surjective (y,0)
    refine ⟨a, ?_⟩
    change (e' : X →L[ℝ] Y × ℝ) a = (y,0) at ha
    rw [he',hd'] at ha
    exact congrArg Prod.fst ha
  let U := hstr.toOpenPartialHomeomorph G
  have hu : (0:X) ∈ U.source := hstr.mem_toOpenPartialHomeomorph_source
  obtain ⟨p,hp⟩ := hG
  have hp₁ : p 1 = (continuousMultilinearCurryFin1 ℝ X (Y × ℝ)).symm e.toContinuousLinearMap := by
    apply (continuousMultilinearCurryFin1 ℝ X (Y × ℝ)).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hp.hasFDerivAt.unique dG
  have inv : AnalyticAt ℝ U.symm (G 0) := (U.hasFPowerSeriesAt_symm hu hp (i := e) hp₁).analyticAt
  let lift := ContinuousLinearMap.inr ℝ Y ℝ
  have zeroG : G 0 = lift 0 := Prod.ext hz l.map_zero
  let γ := fun s => U.symm (lift s)
  have hγ : AnalyticAt ℝ γ 0 := (zeroG ▸ inv).comp (lift.analyticAt 0)
  refine ⟨l,γ,?_,hγ,?_,hsurj,?_⟩
  · change U.symm (lift 0) = 0
    rw [← zeroG]
    exact U.left_inv hu
  · have hright : ∀ᶠ y in 𝓝 (lift 0), G (U.symm y) = y := zeroG ▸ hstr.eventually_right_inverse
    filter_upwards [lift.continuous.continuousAt.tendsto.eventually hright] with s hs
    exact ⟨congrArg Prod.fst hs,congrArg Prod.snd hs⟩
  · filter_upwards [hstr.eventually_left_inverse] with x hx
    intro hx₀
    have gl : G x = lift (l x) := Prod.ext hx₀ rfl
    change U.symm (lift (l x)) = x
    rw [← gl]
    exact hx

/-- Adding a single column increases the Fredholm index by one, including
the case when the new column lies in the old range. -/
theorem fredholm_column {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) (c : ℝ →L[ℝ] Y) (hT : T.IsFredholm) :
    (T.coprod c).IsFredholm ∧ (T.coprod c).toLinearMap.index = T.toLinearMap.index + 1 := by
  let j := ContinuousLinearMap.inl ℝ X ℝ
  let p := LinearMap.snd ℝ X ℝ
  have hr : j.range = p.ker := LinearMap.range_inl ℝ X ℝ
  have e : ((X × ℝ) ⧸ j.range) ≃ₗ[ℝ] ℝ := by
    rw [hr]
    exact p.quotKerEquivOfSurjective (fun t => ⟨(0,t),rfl⟩)
  have hiso : Isometry j := isometry_iff_dist_eq.mpr fun x y => by
    change dist (x,(0:ℝ)) (y,0) = dist x y
    simp [Prod.dist_eq]
  have hj : j.IsFredholm := hiso.isClosedEmbedding.isFredholm (Module.Finite.equiv e.symm)
  have hjindex : j.toLinearMap.index = -1 := by
    rw [LinearMap.index_of_injective (f := j.toLinearMap) hiso.injective,e.finrank_eq,Module.finrank_self]
    rfl
  have hcomp : (T.coprod c).comp j = T := ContinuousLinearMap.ext fun x => by
    change T x+c 0 = T x
    rw [map_zero,add_zero]
  have h := hj.comp_iff_left (f' := T.coprod c) |>.mp (hcomp.symm ▸ hT)
  have idx := h.index_comp hj
  change ((T.coprod c).comp j).toLinearMap.index = (T.coprod c).toLinearMap.index + j.toLinearMap.index at idx
  rw [hcomp,hjindex] at idx
  exact ⟨h,by omega⟩

end Submersion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M]
  [I.Boundaryless] {a h : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r : ℝ)

/-- The frozen criterion on smooth zero modes makes the measured linearized
family surjective. Its kernel is one-dimensional at every such point. -/
theorem parameter_linearization (reg : ParameterRegular g r u) :
    (parameterOperator g hu r).IsFredholm ∧ Function.Surjective (parameterOperator g hu r) ∧
      Module.finrank ℝ (parameterOperator g hu r).ker = 1 := by
  let T := graphAction g hu r 1
  have ⟨hT,iT⟩ := hessian_fredholm g hu r 1
  let : CompleteSpace T.range := hT.isClosed_range.completeSpace_coe
  let : FiniteDimensional ℝ (SectionL2 g ⧸ T.range) := hT.finite_coker
  let : FiniteDimensional ℝ T.rangeᗮ := Module.Finite.equiv T.range.quotientEquivOrthogonal.toLinearEquiv
  have detect : ∀ w ∈ T.rangeᗮ, (∀ k, inner ℝ (couplingColumn g k) w = 0) → w = 0 := by
    intro w hw hcol
    obtain ⟨v,hv,hv₀⟩ := smooth_cokernel g hu r 1 hw
    have hev : Eigen g r u 1 0 (field g v) := (mem_eigenspace_iff g hu r 1 0 v).mp
      (Module.End.mem_eigenspace_iff.mpr (by simpa only [zero_smul] using hv₀))
    have hz := reg _ hev (by rw [← couplingColumn_pair g v,hv]; exact hcol 1)
    have hvz : v = 0 := (field_injective g) (hz.trans (field g).map_zero.symm)
    rw [← hv,hvz,Completion.coe_zero,map_zero]
  obtain ⟨directions,Q,hsolve⟩ := finite_perturbation_solver T hT.isClosed_range (couplingColumn g).toLinearMap detect
  have onto : Function.Surjective (parameterOperator g hu r) := fun y =>
    ⟨(Q y,directions (T.rangeᗮ.orthogonalProjectionOnto y)),hsolve y⟩
  obtain ⟨h,index⟩ := fredholm_column T (couplingColumn g) hT
  change (parameterOperator g hu r).toLinearMap.index = (graphAction g hu r 1).toLinearMap.index + 1 at index
  rw [iT,zero_add,LinearMap.index_of_surjective (f := (parameterOperator g hu r).toLinearMap) onto] at index
  exact ⟨h,onto,by exact_mod_cast index⟩

/-- A single scalar analytic parameter captures the full graph zero set near
a parameter-regular endpoint. The total derivative stays surjective nearby. -/
theorem physical_curve (reg : ParameterRegular g r u) :
    ∃ (l : (GraphHilbert.Space (operator g hu r 1) × ℝ) →L[ℝ] ℝ)
      (γ : ℝ → GraphHilbert.Space (operator g hu r 1) × ℝ),
      γ 0 = 0 ∧ AnalyticAt ℝ γ 0 ∧
      (∀ᶠ t in 𝓝 0, monopoleResidual g hu r (γ t) = 0 ∧ l (γ t) = t) ∧
      (∀ᶠ z in 𝓝 0, Surjective (fderiv ℝ (monopoleResidual g hu r) z)) ∧
      ∀ᶠ z in 𝓝 0, monopoleResidual g hu r z = 0 → γ (l z) = z := by
  obtain ⟨hF,onto,hdim⟩ := parameter_linearization g hu r reg
  exact analytic_curve (monopoleResidual_zero g hu r) (monopoleResidual_analytic g hu r 0)
    (monopoleResidual_derivative g hu r).hasFDerivAt hF onto hdim

/-- The genuine smooth representatives of the slice satisfy the completed
graph equation at exactly their physical displacements. -/
theorem residual_zero_in_slice {s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (huc : Solves g h r u)
    {w : Configuration I M} (hw : Solves g h s w) {ε : ℝ} (hsl : InGraphSlice g r u s w ε) :
    monopoleResidual g huc.1 r (testDisplacement g huc.1 r s hw.1, s-r) = 0 := by
  let v := ofSmooth g (displacement_smooth (r := r) (s := s) g huc.1 hw.1)
  apply Lp.ext
  filter_upwards [monopoleResidual_test g huc.1 r v (s-r),Lp.coeFn_zero (p := 2) (E := Fiber) (μ := g.vol)]
    with x hx hz
  rw [hz]
  change _ = fiberEquiv (sliceResidual g (u := u) r (displacement g r u s w) (s-r) x) at hx
  have gauge : (hessian g r u 1 (displacement g r u s w) x).2.2 = 0 := hsl.1 x
  rw [sliceResidual_displacement g hr hs huc hw, sub_self, gauge] at hx
  exact hx.trans fiberEquiv.map_zero

/-- Every restriction of the graph curve captures the smooth slice
representatives in a sufficiently small graph ball at nearby couplings. -/
theorem capture_in_neighborhood (hr : 0 ≤ r) (huc : Solves g h r u)
    {l : (GraphHilbert.Space (operator g huc.1 r 1) × ℝ) →L[ℝ] ℝ}
    {γ : ℝ → GraphHilbert.Space (operator g huc.1 r 1) × ℝ}
    (hcov : ∀ᶠ z in 𝓝 0, monopoleResidual g huc.1 r z = 0 → γ (l z) = z)
    {N : Set ℝ} (hN : N ∈ 𝓝 0) :
    ∃ ε > 0, ∀ s, 0 ≤ s → |s-r| < ε → ∀ (w : Configuration I M) (hw : Solves g h s w),
      InGraphSlice g r u s w ε → ∃ t ∈ N, γ t = (testDisplacement g huc.1 r s hw.1, s-r) := by
  have hl : ∀ᶠ z in 𝓝 0, l z ∈ N := l.continuous.continuousAt (l.map_zero.symm ▸ hN)
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp (hcov.and hl)
  refine ⟨ε,hε,?_⟩
  intro s hs hsr w hw hsl
  let d := ofSmooth g (displacement_smooth (r := r) (s := s) g huc.1 hw.1)
  let x := (testDisplacement g huc.1 r s hw.1, s-r)
  have hx : dist x 0 < ε := by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨(sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((testGraph_norm_sq g huc.1 d).trans_lt hsl.2),hsr⟩
  obtain ⟨he,hmem⟩ := hh hx
  exact ⟨l x,hmem,he (residual_zero_in_slice g r hr hs huc hw hsl)⟩

/-- At a smooth point of the graph zero curve a nonzero coupling derivative
implies an actual zero gap for the physical Hessian. -/
theorem gap_of_coupling_derivative [ConnectedSpace M] {t s : ℝ} (hs : 0 < s)
    {γ : ℝ → GraphHilbert.Space (operator g hu r 1) × ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hzero : ∀ᶠ y in 𝓝 t, monopoleResidual g hu r (γ y) = 0)
    (hsur : Surjective (fderiv ℝ (monopoleResidual g hu r) (γ t)))
    {w : Configuration I M} (hw : IrreducibleAt g h s w) (hrep : (γ t).1 = testDisplacement g hu r s hw.1.1)
    (hder : deriv (fun y => r + (γ y).2) t ≠ 0) : inGap g s w 1 0 := by
  let X := GraphHilbert.Space (operator g hu r 1)
  let D := (stateDerivative g hu (r := r) (γ t).1).coprod (couplingColumn g)
  have hD := residual_hasFDerivAt g hu (r := r) (γ t)
  have hop : Surjective D := by rwa [hD.fderiv] at hsur
  have hτ : D (deriv γ t) = 0 := by
    have he := hD.comp_hasDerivAt t hγ.hasDerivAt
    have hc : HasDerivAt (fun _ : ℝ => (0 : SectionL2 g)) (D (deriv γ t)) t :=
      he.congr_of_eventuallyEq (hzero.mono fun _ h => h.symm)
    exact hc.unique (hasDerivAt_const t 0)
  have hp : (deriv γ t).2 ≠ 0 := by
    have hq : HasDerivAt (fun y => (γ y).2) (deriv γ t).2 t :=
      (ContinuousLinearMap.snd ℝ X ℝ).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
    rwa [(hq.const_add r).deriv] at hder
  have onto := SliceJacobian.surjective_state_of_coupling_tangent D hop (deriv γ t) hτ hp
  have him : ∃ x, w.spinor x ≠ 0 := by by_contra! hn; exact hw.2 (funext hn)
  intro v hv
  let m := ofSmooth g hv.1
  let n := physicalEquiv g (m : L2 g)
  obtain ⟨x,hx⟩ := onto n
  have hx' : stateDerivative g hu (r := r) (testDisplacement g hu r s hw.1.1) x = n := by
    change stateDerivative g hu (γ t).1 x + couplingColumn g 0 = n at hx
    simpa only [map_zero,add_zero,hrep] using hx
  have hn := stateDerivative_orthogonal g hu hw.1 him hs hv (r := r) x
  change inner ℝ (stateDerivative g hu (r := r) (testDisplacement g hu r s hw.1.1) x) n = 0 at hn
  rw [hx'] at hn
  have hmeas : smoothAsLp g m = 0 := (physicalEquiv_coe g m).symm.trans (inner_self_eq_zero.mp hn)
  have hm : m = 0 := norm_eq_zero.mp (by rw [← norm_smoothAsLp g, hmeas, norm_zero])
  exact (congrArg (field g) hm).trans (map_zero _)

/-- The fixed-perturbation graph curve gives a gap at every smooth irreducible
point with nonzero coupling derivative and covers the smooth slice solutions at
the scale of each neighborhood of its origin. -/
theorem regular_graph_chart [ConnectedSpace M] (hr : 0 < r) (huc : Solves g h r u)
    (reg : ParameterRegular g r u) :
    ∃ γ : ℝ → GraphHilbert.Space (operator g huc.1 r 1) × ℝ,
      γ 0 = 0 ∧ AnalyticAt ℝ γ 0 ∧
      (∀ᶠ t in 𝓝 0, monopoleResidual g huc.1 r (γ t) = 0) ∧
      (∀ᶠ t in 𝓝 0, ∀ (w : Configuration I M) (hw : IrreducibleAt g h (r + (γ t).2) w),
        (γ t).1 = testDisplacement g huc.1 r (r + (γ t).2) hw.1.1 →
        deriv (fun y => r + (γ y).2) t ≠ 0 → inGap g (r + (γ t).2) w 1 0) ∧
      ∀ N ∈ 𝓝 (0 : ℝ), ∃ ε > 0, ∀ s, 0 ≤ s → |s-r| < ε → ∀ (w : Configuration I M) (hw : Solves g h s w),
        InGraphSlice g r u s w ε → ∃ t ∈ N, γ t = (testDisplacement g huc.1 r s hw.1, s-r) := by
  obtain ⟨l,γ,h₀,hγ,hz,hsur,hcov⟩ := physical_curve g huc.1 r reg
  have hres := hz.mono fun _ h => h.1
  refine ⟨γ,h₀,hγ,hres,?_,fun _ hn => capture_in_neighborhood g r hr.le huc hcov hn⟩
  have hnear := hγ.continuousAt.tendsto.eventually (show
      ∀ᶠ z in 𝓝 (γ 0), Surjective (fderiv ℝ (monopoleResidual g huc.1 r) z) by rwa [h₀])
  have hc : ContinuousAt (fun t => r + (γ t).2) 0 :=
    continuousAt_const.add (continuous_snd.continuousAt.comp hγ.continuousAt)
  have hp := hc.eventually (lt_mem_nhds (show 0 < r + (γ 0).2 by simpa [h₀] using hr))
  filter_upwards [hγ.eventually_analyticAt, hres.eventually_nhds, hnear, hp] with t ht hzt hd hpos w hw he
  exact gap_of_coupling_derivative g huc.1 r hpos ht.differentiableAt hzt hd hw he

end Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphCurve
