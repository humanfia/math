-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/LocalExistence/Phase.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/LocalExistence/Curve.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/LocalExistence/Phase.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Curvature

universe u uE uH

private theorem clock_eq_at
    (phi : Real → Real) {a b s0 : Real}
    (hs0 : s0 ∈ Ioo a b)
    (hphi : ∀ s ∈ Ioo a b, HasDerivAt phi 1 s)
    (hval : phi s0 = s0) :
    ∀ s ∈ Ioo a b, phi s = s := by
  let psi : Real → Real := phi - id
  have hconst (s : Real) (hs : s ∈ Ioo a b) :
      HasDerivAt psi 0 s := by
    simpa only [psi, sub_self] using (hphi s hs).sub (hasDerivAt_id s)
  intro s hs
  have hkey : psi s = psi s0 := by
    apply Convex.is_const_of_fderivWithin_eq_zero (𝕜 := Real)
      (convex_Ioo a b) (f := psi) (s := Ioo a b)
    · intro q hq
      exact (hconst q hq).differentiableAt.differentiableWithinAt
    · intro q hq
      have huniq : UniqueDiffWithinAt Real (Ioo a b) q :=
        isOpen_Ioo.uniqueDiffWithinAt hq
      have hfd : HasFDerivWithinAt psi
          (ContinuousLinearMap.smulRight (1 : Real →L[Real] Real) (0 : Real))
          (Ioo a b) q :=
        ((hconst q hq).hasDerivWithinAt).hasFDerivWithinAt
      rw [hfd.fderivWithin huniq]
      ext
      simp
    · exact hs
    · exact hs0
  simp only [psi, Pi.sub_apply, id_eq] at hkey
  rw [hval] at hkey
  linarith

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : RealTimeInterval}

theorem exists_lPhaseSolution_at
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T : Real) (x0 : M) (s0 : Real) (z0 : E × E)
    (hT : T - s0 ^ 2 ∈ D.regular)
    (hz : z0.1 ∈ interior (extChartAt I x0).target) :
    ∃ (epsilon : Real) (_ : 0 < epsilon) (z : Real → E × E),
      z s0 = z0 ∧
        ∀ s ∈ Ioo (s0 - epsilon) (s0 + epsilon),
          HasDerivAt z (lPhaseField S T x0 s (z s)) s := by
  let : CompleteSpace E := FiniteDimensional.complete Real E
  let vf0 : Real × (E × E) → Real × (E × E) := fun p ↦
    ((1 : Real), lPhaseField S T x0 p.1 p.2)
  let vf : (p : Real × (E × E)) →
      TangentSpace (modelWithCornersSelf Real (Real × (E × E))) p := fun p ↦
    (tangentSpaceModelContinuousLinearEquiv
      (I := modelWithCornersSelf Real (Real × (E × E))) p).symm (vf0 p)
  have hphase : ContDiffAt Real 1
      (Function.uncurry (lPhaseField S T x0)) (s0, z0) :=
    (lPhaseField_smoothAt S hS T x0 hT hz).of_le (by norm_num)
  have hvf : ContDiffAt Real 1 vf0 (s0, z0) :=
    contDiffAt_const.prodMk hphase
  have hsection :
      ContMDiffAt (modelWithCornersSelf Real (Real × (E × E)))
        ((modelWithCornersSelf Real (Real × (E × E))).prod
          (modelWithCornersSelf Real (Real × (E × E)))) 1
        (fun p : Real × (E × E) ↦
          (⟨p, vf p⟩ : TangentBundle
            (modelWithCornersSelf Real (Real × (E × E)))
            (Real × (E × E)))) (s0, z0) := by
    rw [Bundle.contMDiffAt_section]
    simpa only [vf, tangentSpaceModelContinuousLinearEquiv_symm_apply,
      trivializationAt_model_space_apply] using hvf.contMDiffAt
  obtain ⟨c, hc0, hcurve⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless
      (v := vf) (x₀ := (s0, z0)) (t₀ := s0) hsection
  rw [IsMIntegralCurveAt, Filter.eventually_iff_exists_mem] at hcurve
  obtain ⟨U, hU, hcurveU⟩ := hcurve
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨epsilon, hepsilon, hball⟩ := hU
  refine ⟨epsilon, hepsilon, fun s ↦ (c s).2, ?_, ?_⟩
  · change (c s0).2 = z0
    rw [hc0]
  · intro s hs
    have hsU : s ∈ U := by
      apply hball
      simpa only [Real.ball_eq_Ioo] using hs
    let X : Real → ∀ z : E × E,
        TangentSpace (modelWithCornersSelf Real (E × E)) z := fun r z ↦
      (tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real (E × E)) z).symm
        (lPhaseField S T x0 r z)
    have hcurveX : ∀ r ∈ U,
        HasMFDerivAt (modelWithCornersSelf Real Real)
          ((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real (E × E))) c r
          ((1 : Real →L[Real] Real).smulRight
            (DifferentialGeometry.Analysis.ODE.autonomizedFlowVF X (c r))) := by
      intro r hr
      refine (hcurveU r hr).congr_mfderiv ?_
      congr 1
    have hcderiv :
        HasMFDerivAt (modelWithCornersSelf Real Real)
          ((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real (E × E))) c s
          ((1 : Real →L[Real] Real).smulRight
            (DifferentialGeometry.Analysis.ODE.autonomizedFlowVF X (c s))) := by
      exact hcurveX s hsU
    have hs0 : s0 ∈ Ioo (s0 - epsilon) (s0 + epsilon) := by
      constructor <;> linarith
    have htime : ∀ r ∈ Ioo (s0 - epsilon) (s0 + epsilon),
        (c r).1 = r := by
      apply clock_eq_at (fun r ↦ (c r).1) hs0
      · intro r hr
        have hrU : r ∈ U := by
          apply hball
          simpa only [Real.ball_eq_Ioo] using hr
        apply DifferentialGeometry.Analysis.ODE.autonomizedFlow_fst_hasDerivAt
          (I := modelWithCornersSelf Real (E × E)) X c r
        exact hcurveX r hrU
      · rw [hc0]
    have hsnd :=
      DifferentialGeometry.Analysis.ODE.autonomizedFlow_snd_hasMFDerivAt
        (I := modelWithCornersSelf Real (E × E)) X c s hcderiv
    rw [htime s hs] at hsnd
    have hsnd' := hasMFDerivAt_iff_hasFDerivAt.mp hsnd
    change HasFDerivAt (fun s => (c s).2)
      (ContinuousLinearMap.toSpanSingleton Real
        (lPhaseField S T x0 s (c s).2)) s
    refine hsnd'.congr_fderiv ?_
    rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    congr 1

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/LocalExistence/Phase.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/LocalExistence/Curve.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : RealTimeInterval}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_lRegularizedCurve_at
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T s0 : Real) (x : M) (A0 : TangentSpace I x)
    (hT : T - s0 ^ 2 ∈ D.regular) :
    ∃ (epsilon : Real) (_ : 0 < epsilon) (alpha : Real → M),
      alpha s0 = x ∧
        lVelocity (I := I) alpha s0 = A0 ∧
        ∀ s ∈ Ioo (s0 - epsilon) (s0 + epsilon),
          MDifferentiableAt (modelWithCornersSelf Real Real) I alpha s ∧
            DifferentiableAt Real
              (chartRepAt (I := I) alpha
                (fun r : Real ↦ lVelocity (I := I) alpha r) s) s ∧
            covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha
                (fun r : Real ↦ lVelocity (I := I) alpha r) s =
              lRegularizedAccel S T s (alpha s) (lVelocity (I := I) alpha s) := by
  let z0 : E × E :=
    (extChartAt I x x, trivToE (I := I) x x A0)
  have hz0pos : z0.1 ∈ interior (extChartAt I x).target := by
    apply mem_interior_iff_mem_nhds.mpr
    simpa only [z0] using extChartAt_target_mem_nhds (I := I) x
  obtain ⟨epsilon0, hepsilon0, z, hz0, hsol⟩ :=
    exists_lPhaseSolution_at S hS T x s0 z0 hT hz0pos
  have hs00 : s0 ∈ Ioo (s0 - epsilon0) (s0 + epsilon0) := by
    constructor <;> linarith
  have hzder0 := hsol s0 hs00
  have hpos0 : (z s0).1 ∈ interior (extChartAt I x).target := by
    rw [hz0]
    exact hz0pos
  have hinterval : ∀ᶠ s in nhds s0,
      s ∈ Ioo (s0 - epsilon0) (s0 + epsilon0) :=
    isOpen_Ioo.mem_nhds hs00
  have hpos : ∀ᶠ s in nhds s0,
      (z s).1 ∈ interior (extChartAt I x).target :=
    hzder0.continuousAt.fst.eventually (isOpen_interior.mem_nhds hpos0)
  have hgood : ∀ᶠ s in nhds s0,
      s ∈ Ioo (s0 - epsilon0) (s0 + epsilon0) ∧
        (z s).1 ∈ interior (extChartAt I x).target := by
    filter_upwards [hinterval, hpos] with s hs hsp
    exact ⟨hs, hsp⟩
  obtain ⟨epsilon, hepsilon, hsmall⟩ :=
    Metric.eventually_nhds_iff.mp hgood
  let alpha : Real → M := lPhaseCurve (I := I) x z
  let A : ∀ s, TangentSpace I (alpha s) := lPhaseVelocity (I := I) x z
  have hdata : ∀ s ∈ Ioo (s0 - epsilon) (s0 + epsilon),
      s ∈ Ioo (s0 - epsilon0) (s0 + epsilon0) ∧
        (z s).1 ∈ interior (extChartAt I x).target := by
    intro s hs
    apply hsmall
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hvel : EqOn (fun s ↦ lVelocity (I := I) alpha s) A
      (Ioo (s0 - epsilon) (s0 + epsilon)) := by
    intro s hs
    have hsdata := hdata s hs
    have hzs := hsol s hsdata.1
    have hq : HasDerivAt (fun r : Real ↦ (z r).1) (z s).2 s := by
      have h := hasFDerivAt_fst.comp_hasDerivAt s hzs
      simpa [lPhaseField, Function.comp_def] using h
    with_unfolding_all exact
      (lPhase_velocity (I := I) x z s hq hsdata.2)
  have hs0 : s0 ∈ Ioo (s0 - epsilon) (s0 + epsilon) := by
    constructor <;> linarith
  have halpha0 : alpha s0 = x := by
    simp only [alpha, lPhaseCurve, hz0, z0]
    exact (extChartAt I x).left_inv (mem_extChartAt_source (I := I) x)
  refine ⟨epsilon, hepsilon, alpha, halpha0, ?_, ?_⟩
  · have hvel0 : lVelocity (I := I) alpha s0 = A s0 := hvel hs0
    rw [hvel0]
    change trivFromE (I := I) x (alpha s0) (z s0).2 = A0
    rw [halpha0, hz0]
    simp only [z0]
    exact trivFromE_trivToE (I := I) x
      (FiberBundle.mem_baseSet_trivializationAt' x) A0
  · intro s hs
    have hsdata := hdata s hs
    have hzs := hsol s hsdata.1
    have hq : HasDerivAt (fun r : Real ↦ (z r).1) (z s).2 s := by
      have h := hasFDerivAt_fst.comp_hasDerivAt s hzs
      simpa [lPhaseField, Function.comp_def] using h
    have hv : HasDerivAt (fun r : Real ↦ (z r).2)
        (lPhaseField S T x s (z s)).2 s := by
      have h := hasFDerivAt_snd.comp_hasDerivAt s hzs
      simpa [Function.comp_def] using h
    have hfield : (fun r ↦ lVelocity (I := I) alpha r) =ᶠ[nhds s] A :=
      hvel.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
    have halpha : MDifferentiableAt
        (modelWithCornersSelf Real Real) I alpha s := by
      simpa only [alpha] using
        lPhaseCurve_mdiff (I := I) x z s hq.differentiableAt hsdata.2
    have hAdiff : DifferentiableAt Real
        (chartRepAt (I := I) alpha A s) s := by
      simpa only [alpha, A] using lPhaseVelocity_diff (I := I) x z s
        hq.differentiableAt hv.differentiableAt hsdata.2
    have hveldiff : DifferentiableAt Real
        (chartRepAt (I := I) alpha
          (fun r : Real ↦ lVelocity (I := I) alpha r) s) s :=
      hAdiff.congr_of_eventuallyEq
        (chartRepAt_eventuallyEq_of_eventuallyEq (I := I) alpha hfield)
    refine ⟨halpha, hveldiff, ?_⟩
    calc
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha
          (fun r : Real ↦ lVelocity (I := I) alpha r) s =
        covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha A s :=
          covDerivAlong_congr_of_eventuallyEq
            (I := I) (S.base.metric (T - s ^ 2)) alpha hfield
      _ = lRegularizedAccel S T s (alpha s) (A s) := by
        simpa only [alpha, A] using
          lPhase_accel S T x z s hzs hsdata.2
      _ = lRegularizedAccel S T s (alpha s)
          (lVelocity (I := I) alpha s) := by
        rw [hfield.eq_of_nhds]

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/LocalExistence/Curve.lean ======
