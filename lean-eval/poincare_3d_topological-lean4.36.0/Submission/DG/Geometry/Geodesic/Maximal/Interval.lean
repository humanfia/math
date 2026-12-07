-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Geodesic/Flow/VectorField.lean, DifferentialGeometry/Analysis/ODE/Flow/Uniqueness.lean, DifferentialGeometry/Geometry/Geodesic/Flow/Uniqueness.lean, DifferentialGeometry/Geometry/Geodesic/Maximal/Interval.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Submission.DG.Geometry.Geodesic.Equation.Basic
import Submission.DG.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Submission.DG.Geometry.Geodesic.Local.Existence
import Submission.DG.Geometry.Comparison.Variation.Curve.PathLength

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Geodesic/Flow/VectorField.lean ======
section


noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open TangentBundle
  (chartFiberCoord chartFiberCoord_eq_tangentCoordChange extChartAt_tangent_apply_fst
    extChartAt_tangent_apply_snd_tangentCoordChange fst_continuousLinearMapAt_secondaryTriv
    secondaryTrivFiberComponentMap snd_continuousLinearMapAt_secondaryTriv)

namespace DifferentialGeometry.Geometry.Riemannian.Geodesic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]

omit [NeZero (Module.finrank ℝ E)] in
theorem geodesicVectorFieldChart_fst
    (g : SmoothRiemannianMetric I M) (α : M)
    {p : TangentBundle I M}
    (hp : p.proj ∈ (chartAt H α).source) :
    (geodesicVectorFieldChart (I := I) g α p : E × E).1 = (p.snd : E) := by
  classical
  have hp_dom : p ∈ geodesicChartDomain (I := I) α := hp
  have htriv := trivializationAt_apply_geodesicVectorFieldChart
    (I := I) g α (p := p) hp_dom
  set e := trivializationAt (E × E) (TangentSpace I.tangent)
    (⟨α, (0 : E)⟩ : TangentBundle I M) with he_def
  have hp_base : p ∈ e.baseSet := by
    rw [he_def, ← geodesicChartDomain_eq_trivBaseSet (I := I) α]
    exact hp_dom
  have hcoe :=
    e.coe_linearMapAt_of_mem (R := ℝ) hp_base
  have hlin_at_gvf :
      (e.continuousLinearMapAt ℝ p) (geodesicVectorFieldChart (I := I) g α p) =
        geodesicVectorFieldChartFiber (I := I) g α p := by
    have h2 := congrArg Prod.snd htriv
    change (e.linearMapAt ℝ p) (geodesicVectorFieldChart (I := I) g α p) = _
    have hh := congrFun hcoe (geodesicVectorFieldChart (I := I) g α p)
    rw [hh]; exact h2
  have hfst_eq :
      ((e.continuousLinearMapAt ℝ p) (geodesicVectorFieldChart (I := I) g α p)).1 =
        (geodesicVectorFieldChartFiber (I := I) g α p).1 :=
    congrArg Prod.fst hlin_at_gvf
  have hLHS :
      ((e.continuousLinearMapAt ℝ p) (geodesicVectorFieldChart (I := I) g α p)).1 =
        tangentCoordChange I p.proj α p.proj
          ((geodesicVectorFieldChart (I := I) g α p : E × E).1) :=
    fst_continuousLinearMapAt_secondaryTriv (I := I) (α := α) (p := p) hp
      (geodesicVectorFieldChart (I := I) g α p)
  have hRHS :
      (geodesicVectorFieldChartFiber (I := I) g α p).1 =
        tangentCoordChange I p.proj α p.proj (p.snd : E) := by
    change chartFiberCoord (I := I) α p = _
    exact chartFiberCoord_eq_tangentCoordChange (I := I) (α := α) (p := p) hp
  have hcc_eq :
      tangentCoordChange I p.proj α p.proj
          ((geodesicVectorFieldChart (I := I) g α p : E × E).1) =
        tangentCoordChange I p.proj α p.proj (p.snd : E) := by
    rw [← hLHS, hfst_eq, hRHS]
  have hp_E_source : p.proj ∈ (extChartAt I p.proj).source :=
    mem_extChartAt_source (I := I) p.proj
  have hp_E_source_α : p.proj ∈ (extChartAt I α).source := by
    rw [extChartAt_source]; exact hp
  have hself :
      tangentCoordChange I p.proj p.proj p.proj
          ((geodesicVectorFieldChart (I := I) g α p : E × E).1) =
        (geodesicVectorFieldChart (I := I) g α p : E × E).1 :=
    tangentCoordChange_self (I := I) (x := p.proj) (z := p.proj)
      (v := (geodesicVectorFieldChart (I := I) g α p : E × E).1) hp_E_source
  have hself_snd :
      tangentCoordChange I p.proj p.proj p.proj (p.snd : E) = p.snd :=
    tangentCoordChange_self (I := I) (x := p.proj) (z := p.proj)
      (v := p.snd) hp_E_source
  have h_comp1 :
      tangentCoordChange I α p.proj p.proj
          (tangentCoordChange I p.proj α p.proj
            ((geodesicVectorFieldChart (I := I) g α p : E × E).1)) =
        tangentCoordChange I p.proj p.proj p.proj
          ((geodesicVectorFieldChart (I := I) g α p : E × E).1) :=
    tangentCoordChange_comp (I := I) (w := p.proj) (x := α) (y := p.proj)
      (z := p.proj)
      (v := (geodesicVectorFieldChart (I := I) g α p : E × E).1)
      ⟨⟨hp_E_source, hp_E_source_α⟩, hp_E_source⟩
  have h_comp2 :
      tangentCoordChange I α p.proj p.proj
          (tangentCoordChange I p.proj α p.proj (p.snd : E)) =
        tangentCoordChange I p.proj p.proj p.proj (p.snd : E) :=
    tangentCoordChange_comp (I := I) (w := p.proj) (x := α) (y := p.proj)
      (z := p.proj) (v := p.snd) ⟨⟨hp_E_source, hp_E_source_α⟩, hp_E_source⟩
  have : (geodesicVectorFieldChart (I := I) g α p : E × E).1 = p.snd := by
    rw [← hself]
    rw [← h_comp1]
    rw [hcc_eq]
    rw [h_comp2]
    exact hself_snd
  exact this

omit [NeZero (Module.finrank ℝ E)] in
omit [Module.Finite ℝ E] in
private lemma tangentCoordChange_eq_chartTransitionAt [I.Boundaryless]
    (x y : M) (z : M) :
    tangentCoordChange I x y z =
      chartTransitionAt (I := I) x y (extChartAt I x z) := by
  rw [tangentCoordChange_def, chartTransitionAt_def, chartTransitionMap_def]
  have h : (Set.range I : Set E) = Set.univ :=
    ModelWithCorners.Boundaryless.range_eq_univ (I := I)
  rw [h, fderivWithin_univ]

private def applyJacobian (α : M) (p : TangentBundle I M) (z : E × E) : E :=
  chartTransitionAt (I := I) p.proj α z.1 z.2

omit [NeZero (Module.finrank ℝ E)] in
omit [Module.Finite ℝ E] in
private lemma secondaryTrivSndForm_eventuallyEq_applyJacobian [I.Boundaryless]
    (α : M) {p : TangentBundle I M}
    (hp : p.proj ∈ (chartAt H α).source) :
    secondaryTrivFiberComponentMap (I := I) α p =ᶠ[𝓝 ((extChartAt I.tangent p) p)]
      applyJacobian (I := I) α p := by
  classical
  have hbp1 : ((extChartAt I.tangent p) p).1 = extChartAt I p.proj p.proj :=
    extChartAt_tangent_apply_fst (I := I) (q := p) (p := p)
  set U : Set (E × E) :=
    {z : E × E | z.1 ∈ (extChartAt I p.proj).target ∧
      (extChartAt I p.proj).symm z.1 ∈ (chartAt H α).source} with hU_def
  have hUopen : IsOpen U := by
    have h1 : IsOpen ((extChartAt I p.proj).target) :=
      isOpen_extChartAt_target (I := I) p.proj
    have hcont : ContinuousOn (extChartAt I p.proj).symm (extChartAt I p.proj).target :=
      continuousOn_extChartAt_symm (I := I) p.proj
    have hset : U = (Prod.fst ⁻¹' (extChartAt I p.proj).target) ∩
        (Prod.fst ⁻¹' ((extChartAt I p.proj).target ∩
          (extChartAt I p.proj).symm ⁻¹' (chartAt H α).source)) := by
      ext z
      simp only [hU_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h1, h2⟩
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
    rw [hset]
    refine (h1.preimage continuous_fst).inter ((IsOpen.preimage continuous_fst) ?_)
    exact hcont.isOpen_inter_preimage h1 (chartAt H α).open_source
  have hbp_memU : ((extChartAt I.tangent p) p) ∈ U := by
    rw [hU_def, Set.mem_ofPred_eq, hbp1]
    refine ⟨(extChartAt I p.proj).map_source (mem_extChartAt_source (I := I) p.proj), ?_⟩
    rw [(extChartAt I p.proj).left_inv (mem_extChartAt_source (I := I) p.proj)]
    exact hp
  refine Filter.eventuallyEq_of_mem (hUopen.mem_nhds hbp_memU) ?_
  intro z hz
  obtain ⟨hz_target, hz_source⟩ := hz
  unfold secondaryTrivFiberComponentMap applyJacobian
  rw [tangentCoordChange_eq_chartTransitionAt (I := I) p.proj α ((extChartAt I p.proj).symm z.1)]
  congr 2
  exact (extChartAt I p.proj).right_inv hz_target

omit [NeZero (Module.finrank ℝ E)] in
omit [Module.Finite ℝ E] in
private lemma differentiableAt_chartTransitionAt [I.Boundaryless]
    (α β : M) {x : E} (hx : x ∈ chartTransitionSource (I := I) α β) :
    DifferentiableAt ℝ (fun z => chartTransitionAt (I := I) α β z) x := by
  have h_open : IsOpen (chartTransitionSource (I := I) α β) :=
    chartTransitionSource_isOpen (I := I) α β
  have hsmooth : ContDiffOn ℝ ∞ (fun z => (chartTransitionAt (I := I) α β z : E →L[ℝ] E))
      (chartTransitionSource (I := I) α β) :=
    chartTransitionAt_smooth (I := I) α β
  exact (hsmooth.contDiffAt (h_open.mem_nhds hx)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
omit [Module.Finite ℝ E] in
private lemma fderiv_applyJacobian_apply [I.Boundaryless]
    (α : M) {p : TangentBundle I M}
    (hp : p.proj ∈ (chartAt H α).source)
    (w : E × E) :
    fderiv ℝ (applyJacobian (I := I) α p) ((extChartAt I.tangent p) p) w =
      chartTransitionAt (I := I) p.proj α ((extChartAt I.tangent p) p).1 w.2 +
        (fderiv ℝ (fun z => chartTransitionAt (I := I) p.proj α z)
          ((extChartAt I.tangent p) p).1 w.1) (((extChartAt I.tangent p) p).2) := by
  classical
  set bp := (extChartAt I.tangent p) p with hbp
  have hbp1 : bp.1 = extChartAt I p.proj p.proj := by
    rw [hbp]
    exact extChartAt_tangent_apply_fst (I := I) (q := p) (p := p)
  have hx_source : bp.1 ∈ chartTransitionSource (I := I) p.proj α := by
    rw [hbp1]
    exact extChartAt_mem_chartTransitionSource (I := I) p.proj α
      (mem_chart_source H p.proj) hp
  set c : E × E → (E →L[ℝ] E) := fun z => chartTransitionAt (I := I) p.proj α z.1 with hc
  set u : E × E → E := fun z => z.2 with hu
  have hcA : DifferentiableAt ℝ (fun z => chartTransitionAt (I := I) p.proj α z) bp.1 :=
    differentiableAt_chartTransitionAt (I := I) p.proj α hx_source
  have hc_diff : DifferentiableAt ℝ c bp :=
    hcA.comp bp (differentiableAt_fst)
  have hu_diff : DifferentiableAt ℝ u bp := differentiableAt_snd
  have hfd : fderiv ℝ (fun z => (c z) (u z)) bp =
      (c bp).comp (fderiv ℝ u bp) + (fderiv ℝ c bp).flip (u bp) :=
    fderiv_clm_apply hc_diff hu_diff
  have happly_eq : applyJacobian (I := I) α p = fun z => (c z) (u z) := by
    funext z; rfl
  rw [happly_eq, hfd]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  have hu_fderiv : fderiv ℝ u bp = ContinuousLinearMap.snd ℝ E E := fderiv_snd
  rw [hu_fderiv]
  have hc_fderiv : fderiv ℝ c bp w =
      (fderiv ℝ (fun z => chartTransitionAt (I := I) p.proj α z) bp.1) (w.1) := by
    have hceq : c = (fun x => chartTransitionAt (I := I) p.proj α x) ∘ Prod.fst := by
      funext z; rfl
    rw [hceq]
    rw [fderiv_comp bp hcA differentiableAt_fst]
    simp only [ContinuousLinearMap.comp_apply, fderiv_fst, ContinuousLinearMap.coe_fst']
  rw [hc_fderiv]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem geodesicVectorFieldChart_eq_geodesicVectorField
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    {p : TangentBundle I M}
    (hp : p.proj ∈ (chartAt H α).source) :
    geodesicVectorFieldChart (I := I) g α p = geodesicVectorField (I := I) g p := by
  classical
  set x₀ := extChartAt I p.proj p.proj with hx₀
  set bp := (extChartAt I.tangent p) p with hbp
  set pModel : E := tangentSpaceModelContinuousLinearEquiv (I := I) p.proj p.snd with hpModel
  have hbp1 : bp.1 = x₀ := by
    rw [hbp, hx₀]
    exact extChartAt_tangent_apply_fst (I := I) (q := p) (p := p)
  have hbp2 : bp.2 = pModel := by
    rw [hbp]
    rw [extChartAt_tangent_apply_snd_tangentCoordChange (I := I) (q := p) (p := p)
      (mem_chart_source H p.proj)]
    rw [hpModel, tangentSpaceModelContinuousLinearEquiv_apply]
    exact tangentCoordChange_self (I := I) (x := p.proj) (z := p.proj) (v := p.snd)
      (mem_extChartAt_source (I := I) p.proj)
  have hx_source : x₀ ∈ chartTransitionSource (I := I) p.proj α :=
    extChartAt_mem_chartTransitionSource (I := I) p.proj α
      (mem_chart_source H p.proj) hp
  have hfst : (geodesicVectorFieldChart (I := I) g α p : E × E).1 =
      (geodesicVectorField (I := I) g p : E × E).1 := by
    rw [geodesicVectorFieldChart_fst (I := I) g α hp]
    rfl
  have hsnd : (geodesicVectorFieldChart (I := I) g α p : E × E).2 =
      (geodesicVectorField (I := I) g p : E × E).2 := by
    set X := (geodesicVectorFieldChart (I := I) g α p : E × E).2 with hX
    have hgvf1 : (geodesicVectorFieldChart (I := I) g α p : E × E).1 = pModel := by
      rw [hpModel, tangentSpaceModelContinuousLinearEquiv_apply]
      exact geodesicVectorFieldChart_fst (I := I) g α hp
    have hp_dom : p ∈ geodesicChartDomain (I := I) α := hp
    have htriv := trivializationAt_apply_geodesicVectorFieldChart
      (I := I) g α (p := p) hp_dom
    set e := trivializationAt (E × E) (TangentSpace I.tangent)
      (⟨α, (0 : E)⟩ : TangentBundle I M) with he_def
    have hp_base : p ∈ e.baseSet := by
      rw [he_def, ← geodesicChartDomain_eq_trivBaseSet (I := I) α]; exact hp_dom
    have hcoe := e.coe_linearMapAt_of_mem (R := ℝ) hp_base
    have hlin_at_gvf :
        (e.continuousLinearMapAt ℝ p) (geodesicVectorFieldChart (I := I) g α p) =
          geodesicVectorFieldChartFiber (I := I) g α p := by
      have h2 := congrArg Prod.snd htriv
      change (e.linearMapAt ℝ p) (geodesicVectorFieldChart (I := I) g α p) = _
      have hh := congrFun hcoe (geodesicVectorFieldChart (I := I) g α p)
      rw [hh]; exact h2
    have hsnd_clm :
        ((e.continuousLinearMapAt ℝ p) (geodesicVectorFieldChart (I := I) g α p)).2 =
          (fderivWithin ℝ (secondaryTrivFiberComponentMap (I := I) α p) (range I.tangent) bp)
            (geodesicVectorFieldChart (I := I) g α p) :=
      snd_continuousLinearMapAt_secondaryTriv (I := I) (α := α) (p := p) hp
        (geodesicVectorFieldChart (I := I) g α p)
    have hkey0 : (geodesicVectorFieldChartFiber (I := I) g α p).2 =
        (fderivWithin ℝ (secondaryTrivFiberComponentMap (I := I) α p) (range I.tangent) bp)
          (geodesicVectorFieldChart (I := I) g α p) := by
      rw [← hsnd_clm, hlin_at_gvf]
    have hrangeT : (range (I.tangent) : Set (E × E)) = Set.univ :=
      ModelWithCorners.Boundaryless.range_eq_univ (I := I.tangent)
    have hfderiv_eq :
        fderivWithin ℝ (secondaryTrivFiberComponentMap (I := I) α p) (range I.tangent) bp =
          fderiv ℝ (applyJacobian (I := I) α p) bp := by
      rw [hrangeT, fderivWithin_univ]
      exact Filter.EventuallyEq.fderiv_eq
        (secondaryTrivSndForm_eventuallyEq_applyJacobian (I := I) α hp)
    rw [hfderiv_eq] at hkey0
    have hfderiv_apply :
        fderiv ℝ (applyJacobian (I := I) α p) bp (geodesicVectorFieldChart (I := I) g α p) =
          chartTransitionAt (I := I) p.proj α x₀ X +
            (fderiv ℝ (fun z => chartTransitionAt (I := I) p.proj α z) x₀ pModel)
              pModel := by
      have := fderiv_applyJacobian_apply (I := I) α hp (geodesicVectorFieldChart (I := I) g α p)
      rw [this, hbp1, hbp2, hgvf1]
    rw [hfderiv_apply] at hkey0
    set Dterm : E := (fderiv ℝ (fun z => chartTransitionAt (I := I) p.proj α z) x₀
      pModel) pModel with hDterm
    set v := chartFiberCoord (I := I) α p with hv
    have hfiber2 : (geodesicVectorFieldChartFiber (I := I) g α p).2 =
        - chartChristoffelContraction (I := I) g α v v (extChartAt I α p.proj) := rfl
    rw [hfiber2] at hkey0
    have htransform :
        chartChristoffelContraction (I := I) g p.proj pModel pModel x₀ =
          chartTransitionAt (I := I) α p.proj
              (chartTransitionMap (I := I) p.proj α x₀)
              (chartChristoffelContraction (I := I) g α
                (chartTransitionAt (I := I) p.proj α x₀ pModel)
                (chartTransitionAt (I := I) p.proj α x₀ pModel)
                (chartTransitionMap (I := I) p.proj α x₀))
            + chartTransitionSecondDerivCorrection (I := I) p.proj α pModel pModel x₀ := by
      have := chartChristoffelContraction_transform (I := I) g p.proj α
        (p := p.proj) (mem_chart_source H p.proj) hp pModel pModel
      rw [hx₀]; exact this
    have hTx₀ : chartTransitionMap (I := I) p.proj α x₀ = extChartAt I α p.proj := by
      rw [hx₀]
      exact chartTransitionMap_apply_extChartAt (I := I) p.proj α (mem_chart_source H p.proj)
    have hJsnd : chartTransitionAt (I := I) p.proj α x₀ pModel = v := by
      rw [hv, hx₀, ← tangentCoordChange_eq_chartTransitionAt (I := I) p.proj α p.proj]
      rw [hpModel, tangentSpaceModelContinuousLinearEquiv_apply]
      exact (chartFiberCoord_eq_tangentCoordChange (I := I) (α := α) (p := p) hp).symm
    rw [hTx₀, hJsnd] at htransform
    have hcorr :
        chartTransitionAt (I := I) α p.proj (extChartAt I α p.proj) Dterm =
          chartTransitionSecondDerivCorrection (I := I) p.proj α pModel pModel x₀ := by
      refine (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).ext_elem (fun k => ?_)
      change chartCoord (E := E) k
          (chartTransitionAt (I := I) α p.proj (extChartAt I α p.proj) Dterm) =
        chartCoord (E := E) k
          (chartTransitionSecondDerivCorrection (I := I) p.proj α pModel pModel x₀)
      rw [chartCoord_chartTransitionAt (I := I) α p.proj (extChartAt I α p.proj) Dterm k]
      rw [chartTransitionSecondDerivCorrection_def]
      rw [show chartCoord (E := E) k
          (∑ k' : Fin (Module.finrank ℝ E),
            (∑ c : Fin (Module.finrank ℝ E),
              chartTransitionJacobianEntry (I := I) α p.proj
                (chartTransitionMap (I := I) p.proj α x₀) k' c *
                (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                    (fun z => chartTransitionJacobianEntry (I := I) p.proj α z c j) x₀ *
                    chartCoord (E := E) i pModel * chartCoord (E := E) j pModel)) •
              DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k') =
          ∑ c : Fin (Module.finrank ℝ E),
              chartTransitionJacobianEntry (I := I) α p.proj
                (chartTransitionMap (I := I) p.proj α x₀) k c *
                (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                    (fun z => chartTransitionJacobianEntry (I := I) p.proj α z c j) x₀ *
                    chartCoord (E := E) i pModel * chartCoord (E := E) j pModel) from ?_]
      · rw [hTx₀]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [hDterm, chartCoord_fderiv_chartTransitionAt
          (I := I) p.proj α hx_source c pModel pModel]
      · rw [chartCoord_def, map_sum, Finsupp.finsetSum_apply]
        rw [Finset.sum_eq_single k]
        · rw [map_smul, Finsupp.smul_apply, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr_self k,
            Finsupp.single_eq_same, smul_eq_mul, mul_one]
        · intro k' _ hk'
          rw [map_smul, Finsupp.smul_apply, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr_self k']
          rw [Finsupp.single_eq_of_ne (Ne.symm hk'), smul_zero]
        · intro hk; exact absurd (Finset.mem_univ k) hk
    have hinv : chartTransitionAt (I := I) α p.proj
        (chartTransitionMap (I := I) p.proj α x₀)
        (chartTransitionAt (I := I) p.proj α x₀ X) = X := by
      have hcomp := chartTransitionAt_comp_chartTransitionAt (I := I) p.proj α hx_source
      have := congrArg (fun L : E →L[ℝ] E => L X) hcomp
      simpa using this
    set RJ : E →L[ℝ] E := chartTransitionAt (I := I) α p.proj
      (chartTransitionMap (I := I) p.proj α x₀) with hRJ
    have happ := congrArg (fun y => RJ y) hkey0
    rw [map_add] at happ
    have hRJ_X : RJ (chartTransitionAt (I := I) p.proj α x₀ X) = X := by
      rw [hRJ]; exact hinv
    rw [hRJ_X] at happ
    have hRJ_D : RJ Dterm =
        chartTransitionSecondDerivCorrection (I := I) p.proj α pModel pModel x₀ := by
      rw [hRJ, hTx₀]; exact hcorr
    rw [hRJ_D] at happ
    rw [map_neg] at happ
    have hRJ_Gamma :
        RJ (chartChristoffelContraction (I := I) g α v v (extChartAt I α p.proj)) =
          chartChristoffelContraction (I := I) g p.proj pModel pModel x₀ -
            chartTransitionSecondDerivCorrection (I := I) p.proj α pModel pModel x₀ := by
      rw [hRJ, hTx₀]
      rw [eq_sub_iff_add_eq]
      exact htransform.symm
    rw [hRJ_Gamma] at happ
    have hXval : X = - chartChristoffelContraction (I := I) g p.proj pModel pModel x₀ := by
      rw [neg_sub, sub_eq_neg_add] at happ
      exact (add_right_cancel happ).symm
    rw [hXval, geodesicVectorField_snd]
    rw [hpModel, tangentSpaceModelContinuousLinearEquiv_apply, hx₀]
  apply Prod.ext hfst hsnd

omit [NeZero (Module.finrank ℝ E)] in
theorem contMDiff_geodesicVectorField
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) :
    ContMDiff I.tangent I.tangent.tangent ∞
      (fun p : TangentBundle I M =>
        (⟨p, geodesicVectorField (I := I) g p⟩ :
          TangentBundle I.tangent (TangentBundle I M))) := by
  intro p
  let α : M := p.proj
  have hp : p.proj ∈ (chartAt H α).source := by
    simp [α]
  have hsmooth := geodesicVectorFieldChart_contMDiffAt (I := I) g α hp
  refine hsmooth.congr_of_eventuallyEq ?_
  have hnhds : geodesicChartDomain (I := I) α ∈ nhds p :=
    (geodesicChartDomain_isOpen (I := I) (M := M) α).mem_nhds hp
  filter_upwards [hnhds] with q hq
  refine TotalSpace.ext rfl ?_
  exact heq_of_eq ((geodesicVectorFieldChart_eq_geodesicVectorField
    (I := I) g α hq).symm)

omit [NeZero (Module.finrank ℝ E)] in
theorem geodesicVectorFieldChart_eq_of_proj_mem
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α α' : M)
    {p : TangentBundle I M}
    (hα : p.proj ∈ (chartAt H α).source)
    (hα' : p.proj ∈ (chartAt H α').source) :
    geodesicVectorFieldChart (I := I) g α p =
      geodesicVectorFieldChart (I := I) g α' p := by
  rw [geodesicVectorFieldChart_eq_geodesicVectorField (I := I) g α hα,
    geodesicVectorFieldChart_eq_geodesicVectorField (I := I) g α' hα']

end DifferentialGeometry.Geometry.Riemannian.Geodesic

end
end
-- ====== end DifferentialGeometry/Geometry/Geodesic/Flow/VectorField.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Uniqueness.lean ======
section


open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  {γ γ' : ℝ → M} {v : (x : M) → TangentSpace I x} {K : Set ℝ} {t₀ : ℝ}

theorem isMIntegralCurveOn_eqOn_of_contMDiff
    (hK : IsOpen K) (hconn : IsPreconnected K) (ht₀ : t₀ ∈ K)
    (hinterior : ∀ t ∈ K, I.IsInteriorPoint (γ t))
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hγ : IsMIntegralCurveOn γ v K) (hγ' : IsMIntegralCurveOn γ' v K)
    (h : γ t₀ = γ' t₀) : EqOn γ γ' K := by
  let s := {t | γ t = γ' t} ∩ K
  suffices hsub : K ⊆ s from fun t ht ↦ (hsub ht).1
  apply hconn.subset_of_closure_inter_subset (s := K) (u := s) _
    ⟨t₀, ht₀, h, ht₀⟩
  · rw [show s = {t | γ t = γ' t} ∩ K from rfl, inter_comm,
      ← Subtype.image_preimage_val, inter_comm, ← Subtype.image_preimage_val,
      image_subset_image_iff Subtype.val_injective, preimage_ofPred_eq]
    intro t ht
    rw [mem_ofPred_eq, Set.mem_eq_mem, ← closure_subtype] at ht
    revert ht t
    apply IsClosed.closure_subset (isClosed_eq _ _)
    · rw [continuous_iff_continuousAt]
      rintro ⟨_, ht⟩
      apply ContinuousAt.comp _ continuousAt_subtype_val
      rw [Subtype.coe_mk]
      exact (hγ.continuousWithinAt ht).continuousAt (hK.mem_nhds ht)
    · rw [continuous_iff_continuousAt]
      rintro ⟨_, ht⟩
      apply ContinuousAt.comp _ continuousAt_subtype_val
      rw [Subtype.coe_mk]
      exact (hγ'.continuousWithinAt ht).continuousAt (hK.mem_nhds ht)
  · rw [isOpen_iff_mem_nhds]
    intro t ht
    have hmem := hK.mem_nhds ht.2
    have heq : γ =ᶠ[𝓝 t] γ' := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt
      (hinterior t ht.2) hv.contMDiffAt (hγ.isMIntegralCurveAt hmem)
      (hγ'.isMIntegralCurveAt hmem) ht.1
    exact (heq.and hmem).mono fun _ hx ↦ hx

theorem isMIntegralCurveOn_eqOn_of_contMDiff_boundaryless [BoundarylessManifold I M]
    (hK : IsOpen K) (hconn : IsPreconnected K) (ht₀ : t₀ ∈ K)
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hγ : IsMIntegralCurveOn γ v K) (hγ' : IsMIntegralCurveOn γ' v K)
    (h : γ t₀ = γ' t₀) : EqOn γ γ' K :=
  isMIntegralCurveOn_eqOn_of_contMDiff hK hconn ht₀
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) hv hγ hγ' h
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Uniqueness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Geodesic/Flow/Uniqueness.lean ======
section


open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem isMIntegralCurveOn_geodesicVectorFieldChart_iff
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : ℝ → TangentBundle I M} {K : Set ℝ}
    (hsrc : ∀ t ∈ K, (f t).proj ∈ (chartAt H α).source) :
    IsMIntegralCurveOn f (geodesicVectorFieldChart (I := I) g α) K ↔
      IsMIntegralCurveOn f (geodesicVectorField (I := I) g) K := by
  constructor <;> intro hf t ht
  · simpa only [geodesicVectorFieldChart_eq_geodesicVectorField
      (I := I) g α (hsrc t ht)] using hf t ht
  · simpa only [geodesicVectorFieldChart_eq_geodesicVectorField
      (I := I) g α (hsrc t ht)] using hf t ht

theorem isMIntegralCurveAt_geodesicVectorFieldChart_iff
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : ℝ → TangentBundle I M} {t : ℝ}
    (hsrc : (f t).proj ∈ (chartAt H α).source) :
    IsMIntegralCurveAt f (geodesicVectorFieldChart (I := I) g α) t ↔
      IsMIntegralCurveAt f (geodesicVectorField (I := I) g) t := by
  constructor <;> intro hf
  all_goals
    have hcont := (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp
      hf.continuousAt
    have hN : (fun u => (f u).proj) ⁻¹' (chartAt H α).source ∈ 𝓝 t :=
      hcont.preimage_mem_nhds ((chartAt H α).open_source.mem_nhds hsrc)
    obtain ⟨K, hK, hfK⟩ := isMIntegralCurveAt_iff.mp hf
    refine isMIntegralCurveAt_iff.mpr ⟨K ∩ (fun u => (f u).proj) ⁻¹'
      (chartAt H α).source, inter_mem hK hN, ?_⟩
  · exact (isMIntegralCurveOn_geodesicVectorFieldChart_iff g α
      (K := K ∩ (fun u => (f u).proj) ⁻¹' (chartAt H α).source)
      (fun _ hu => hu.2)).mp (hfK.mono inter_subset_left)
  · exact (isMIntegralCurveOn_geodesicVectorFieldChart_iff g α
      (K := K ∩ (fun u => (f u).proj) ⁻¹' (chartAt H α).source)
      (fun _ hu => hu.2)).mpr (hfK.mono inter_subset_left)

theorem integralCurve_eqOn [T2Space (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M)
    {f₁ f₂ : ℝ → TangentBundle I M} {K : Set ℝ} {t₀ : ℝ}
    (hK : IsOpen K) (hconn : IsPreconnected K) (ht₀ : t₀ ∈ K)
    (hf₁ : IsMIntegralCurveOn f₁ (geodesicVectorField (I := I) g) K)
    (hf₂ : IsMIntegralCurveOn f₂ (geodesicVectorField (I := I) g) K)
    (heq : f₁ t₀ = f₂ t₀) : EqOn f₁ f₂ K :=
  isMIntegralCurveOn_eqOn_of_contMDiff_boundaryless hK hconn ht₀
    ((contMDiff_geodesicVectorField g).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)) hf₁ hf₂ heq

end DifferentialGeometry.Geometry.Riemannian.Geodesic
end
-- ====== end DifferentialGeometry/Geometry/Geodesic/Flow/Uniqueness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Geodesic/Maximal/Interval.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

def IsGeodesicOnWithInitial
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (s : Set ℝ)
    (p : M) (v : TangentSpace I p) : Prop :=
  ∃ f : ℝ → TangentBundle I M,
    (∀ t, (f t).proj = γ t) ∧
    f 0 = (⟨p, v⟩ : TangentBundle I M) ∧
    IsMIntegralCurveOn f (geodesicVectorField (I := I) g) s

omit [NeZero (Module.finrank ℝ E)] in
lemma IsGeodesicOnWithInitial.isGeodesicAt
    [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {γ : ℝ → M} {s : Set ℝ}
    {p : M} {v : TangentSpace I p} {t : ℝ}
    (hγ : IsGeodesicOnWithInitial (I := I) g γ s p v) (ht : s ∈ 𝓝 t) :
    IsGeodesicAt (I := I) g γ t := by
  obtain ⟨f, hproj, _, hf⟩ := hγ
  have hsrc : (f t).proj ∈ (chartAt H (γ t)).source := by
    rw [hproj t]
    exact mem_chart_source H (γ t)
  exact ⟨γ t, f, hproj, hsrc,
    (isMIntegralCurveAt_geodesicVectorFieldChart_iff g (γ t) hsrc).mpr
      (hf.isMIntegralCurveAt ht)⟩

omit [NeZero (Module.finrank ℝ E)] in
lemma IsGeodesicOnWithInitial.start_eq
    {g : SmoothRiemannianMetric I M} {γ : ℝ → M} {s : Set ℝ}
    {p : M} {v : TangentSpace I p}
    (hγ : IsGeodesicOnWithInitial (I := I) g γ s p v) :
    γ 0 = p := by
  obtain ⟨f, hproj, hf0, _⟩ := hγ
  have h := hproj 0
  simp [hf0] at h
  exact h.symm

omit [NeZero (Module.finrank ℝ E)] in
lemma IsGeodesicOnWithInitial.mono
    {g : SmoothRiemannianMetric I M} {γ : ℝ → M} {s s' : Set ℝ}
    {p : M} {v : TangentSpace I p}
    (hγ : IsGeodesicOnWithInitial (I := I) g γ s p v) (hs : s' ⊆ s) :
    IsGeodesicOnWithInitial (I := I) g γ s' p v := by
  obtain ⟨f, hproj, hf0, hf⟩ := hγ
  exact ⟨f, hproj, hf0, hf.mono hs⟩

def HasGeodesicAt
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    (t : ℝ) : Prop :=
  ∃ γ : ℝ → M, ∃ J : Set ℝ,
    IsOpen J ∧ IsPreconnected J ∧ (0 : ℝ) ∈ J ∧ t ∈ J ∧
      IsGeodesicOnWithInitial (I := I) g γ J p v

def maximalGeodesicInterval
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    Set ℝ :=
  {t : ℝ | HasGeodesicAt (I := I) g p v t}

omit [NeZero (Module.finrank ℝ E)] in
lemma mem_maximalGeodesicInterval_iff
    {g : SmoothRiemannianMetric I M} {p : M} {v : TangentSpace I p}
    {t : ℝ} :
    t ∈ maximalGeodesicInterval (I := I) g p v ↔
      HasGeodesicAt (I := I) g p v t :=
  Iff.rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalGeodesicInterval_isOpen
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    IsOpen (maximalGeodesicInterval (I := I) g p v) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨γ, J, hJ, hJ_conn, h0, ht_in, hγ⟩ := ht
  refine Filter.mem_of_superset (hJ.mem_nhds ht_in) ?_
  intro t' ht'
  exact ⟨γ, J, hJ, hJ_conn, h0, ht', hγ⟩

section LocalExistence

variable [I.Boundaryless] [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
lemma hasGeodesicAt_zero
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    HasGeodesicAt (I := I) g p v 0 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨f, hf0, hf⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless
      (I := I.tangent) (M := TangentBundle I M)
      (v := geodesicVectorField (I := I) g)
      (t₀ := (0 : ℝ)) (x₀ := (⟨p, v⟩ : TangentBundle I M))
      ((contMDiff_geodesicVectorField g).contMDiffAt.of_le (by norm_num))
  rw [isMIntegralCurveAt_iff'] at hf
  obtain ⟨ε, hε, hf_on⟩ := hf
  refine ⟨projectCurve (I := I) f, Metric.ball (0 : ℝ) ε,
    Metric.isOpen_ball, ?_, Metric.mem_ball_self hε, Metric.mem_ball_self hε, ?_⟩
  · exact (convex_ball (0 : ℝ) ε).isPreconnected
  exact ⟨f, fun _ => rfl, hf0, hf_on⟩

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
theorem zero_mem_maximalGeodesicInterval
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    (0 : ℝ) ∈ maximalGeodesicInterval (I := I) g p v :=
  hasGeodesicAt_zero (I := I) g p v

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
theorem maximalGeodesicInterval_nonempty
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    (maximalGeodesicInterval (I := I) g p v).Nonempty :=
  ⟨0, zero_mem_maximalGeodesicInterval (I := I) g p v⟩

end LocalExistence

section MaximalGeodesicDefinition

variable [I.Boundaryless] [CompleteSpace E]

def maximalGeodesicChosenCurve
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    {t : ℝ} (h : HasGeodesicAt (I := I) g p v t) :
    ℝ → M :=
  Classical.choose h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [CompleteSpace E] in
lemma maximalGeodesicChosenCurve_spec
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    {t : ℝ} (h : HasGeodesicAt (I := I) g p v t) :
    ∃ J : Set ℝ, IsOpen J ∧ IsPreconnected J ∧ (0 : ℝ) ∈ J ∧ t ∈ J ∧
      IsGeodesicOnWithInitial (I := I) g
        (maximalGeodesicChosenCurve (I := I) g p v h) J p v :=
  Classical.choose_spec h

def maximalGeodesic
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    (t : ℝ) : M :=
  letI : Decidable (HasGeodesicAt (I := I) g p v t) := Classical.dec _
  if h : HasGeodesicAt (I := I) g p v t then
    maximalGeodesicChosenCurve (I := I) g p v h t
  else p

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [CompleteSpace E] in
lemma maximalGeodesic_of_not_mem
    {g : SmoothRiemannianMetric I M} {p : M} {v : TangentSpace I p}
    {t : ℝ} (ht : t ∉ maximalGeodesicInterval (I := I) g p v) :
    maximalGeodesic (I := I) g p v t = p := by
  unfold maximalGeodesic
  let : Decidable (HasGeodesicAt (I := I) g p v t) := Classical.dec _
  exact dite_eq_right ht

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [CompleteSpace E] in
lemma maximalGeodesic_of_mem
    {g : SmoothRiemannianMetric I M} {p : M} {v : TangentSpace I p}
    {t : ℝ} (h : t ∈ maximalGeodesicInterval (I := I) g p v) :
    maximalGeodesic (I := I) g p v t =
      maximalGeodesicChosenCurve (I := I) g p v h t := by
  unfold maximalGeodesic
  let : Decidable (HasGeodesicAt (I := I) g p v t) := Classical.dec _
  exact dite_eq_left h

end MaximalGeodesicDefinition

section MaximalGeodesicValue

variable [I.Boundaryless] [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
theorem maximalGeodesic_zero
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    maximalGeodesic (I := I) g p v 0 = p := by
  have h0 := zero_mem_maximalGeodesicInterval (I := I) g p v
  rw [maximalGeodesic_of_mem (I := I) (g := g) (p := p) (v := v) h0]
  obtain ⟨_J, _hJ, _hJ_conn, _h0J, _h0J', hγ⟩ :=
    maximalGeodesicChosenCurve_spec (I := I) g p v h0
  exact hγ.start_eq

end MaximalGeodesicValue

section MaximalGeodesicAtTime

variable [I.Boundaryless] [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
theorem exists_isGeodesicAt_of_mem_maximalGeodesicInterval
    {g : SmoothRiemannianMetric I M} {p : M} {v : TangentSpace I p}
    {t : ℝ} (h : t ∈ maximalGeodesicInterval (I := I) g p v) :
    ∃ (γ : ℝ → M) (J : Set ℝ), IsOpen J ∧ (0 : ℝ) ∈ J ∧ t ∈ J ∧
      IsGeodesicOnWithInitial (I := I) g γ J p v ∧
      IsGeodesicAt (I := I) g γ t := by
  obtain ⟨γ, J, hJ, _hJ_conn, h0, ht, hγ⟩ := h
  refine ⟨γ, J, hJ, h0, ht, hγ, ?_⟩
  exact hγ.isGeodesicAt (hJ.mem_nhds ht)

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
theorem exists_isGeodesicAt_zero_of_mem_maximalGeodesicInterval
    {g : SmoothRiemannianMetric I M} {p : M} {v : TangentSpace I p}
    {t : ℝ} (h : t ∈ maximalGeodesicInterval (I := I) g p v) :
    ∃ γ : ℝ → M, γ 0 = p ∧ IsGeodesicAt (I := I) g γ 0 ∧
      IsGeodesicAt (I := I) g γ t := by
  obtain ⟨γ, J, hJ, h0, ht, hγ_initial, hγ_at⟩ :=
    exists_isGeodesicAt_of_mem_maximalGeodesicInterval (I := I) h
  refine ⟨γ, hγ_initial.start_eq, ?_, hγ_at⟩
  exact hγ_initial.isGeodesicAt (hJ.mem_nhds h0)

end MaximalGeodesicAtTime

section MaximalGeodesicMain

variable [I.Boundaryless] [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
theorem maximalGeodesic_properties
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    let I_max := maximalGeodesicInterval (I := I) g p v
    let γ_max := maximalGeodesic (I := I) g p v
    IsOpen I_max ∧ (0 : ℝ) ∈ I_max ∧ γ_max 0 = p ∧
      (∀ t ∉ I_max, γ_max t = p) ∧
      (∀ t ∈ I_max, ∃ γ : ℝ → M, γ 0 = p ∧
        IsGeodesicAt (I := I) g γ 0 ∧ IsGeodesicAt (I := I) g γ t) := by
  refine ⟨maximalGeodesicInterval_isOpen (I := I) g p v,
    zero_mem_maximalGeodesicInterval (I := I) g p v,
    maximalGeodesic_zero (I := I) g p v, ?_, ?_⟩
  · intro t ht
    exact maximalGeodesic_of_not_mem (I := I) ht
  · intro t ht
    exact exists_isGeodesicAt_zero_of_mem_maximalGeodesicInterval (I := I) ht

end MaximalGeodesicMain

section BridgeLemmas

variable [I.Boundaryless] [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [CompleteSpace E] in
lemma isGeodesic_iff_isGeodesicOn_univ
    {g : SmoothRiemannianMetric I M} {γ : ℝ → M} :
    IsGeodesic (I := I) g γ ↔ IsGeodesicOn (I := I) g γ (Set.univ : Set ℝ) := by
  constructor
  · intro hγ
    exact hγ.isGeodesicOn _
  · intro hγ t
    exact hγ t (Set.mem_univ t)

end BridgeLemmas


end Geodesic
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Geodesic/Maximal/Interval.lean ======
