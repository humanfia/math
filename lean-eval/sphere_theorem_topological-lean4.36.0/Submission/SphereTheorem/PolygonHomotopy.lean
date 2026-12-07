import Submission.SphereTheorem.LongHomotopy
import Submission.SphereTheorem.EnergyMinimax

open LeanEval.Geometry.SphereTheorem
open scoped Manifold ContDiff Bundle Topology
open Bundle ContDiff Set VectorField CovariantDerivative Metric Filter

namespace Submission.SphereTheorem

universe uM uP

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]

namespace PolygonHomotopy

omit [CompleteSpace E] [Nonempty M] in
theorem ShortEndpointPair.tangentState_eq_of_map_eq
    (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (state : ↥(boundedSpeedStates (I := I) (M := M) radius))
    (endpoints : ↥(ShortEndpointPair.set (M := M) radius))
    (hmap :
      ShortEndpointPair.map
        (I := I) radius hradius hglobal state = endpoints) :
    ShortEndpointPair.tangentState
        (I := I) radius hradius hglobal endpoints =
      state.1 := by
  have hstate :
      (ShortEndpointPair.homeomorph
        (I := I) radius hradius hglobal).symm endpoints =
        state := by
    apply (ShortEndpointPair.homeomorph
      (I := I) radius hradius hglobal).injective
    rw [(ShortEndpointPair.homeomorph
      (I := I) radius hradius hglobal).apply_symm_apply,
      ShortEndpointPair.homeomorph_apply, hmap]
  exact congrArg Subtype.val hstate

noncomputable def flatStep (time : ℝ) : ℝ :=
  Real.smoothTransition (3 * time - 1)

theorem flatStep_zero : flatStep 0 = 0 := by
  rw [flatStep, Real.smoothTransition.zero_of_nonpos]
  norm_num

theorem flatStep_one : flatStep 1 = 1 := by
  rw [flatStep, Real.smoothTransition.one_of_one_le]
  norm_num

theorem flatStep_contDiff :
    ContDiff ℝ 1 flatStep := by
  unfold flatStep
  fun_prop

theorem hasDerivAt_flatStep (time : ℝ) :
    HasDerivAt flatStep (deriv flatStep time) time :=
  (flatStep_contDiff.contDiffAt.differentiableAt
    (by norm_num)).hasDerivAt

theorem flatStep_deriv_nonneg {time : ℝ}
    (_htime : time ∈ Icc (0 : ℝ) 1) :
    0 ≤ deriv flatStep time := by
  apply Monotone.deriv_nonneg
  apply Real.smoothTransition.monotone.comp
  intro first last hfirstLast
  dsimp only
  linarith

theorem flatStep_monotone :
    Monotone flatStep := by
  apply Real.smoothTransition.monotone.comp
  intro first last hfirstLast
  dsimp only
  linarith

theorem flatStep_eventuallyEq_zero :
    flatStep =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
  filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)]
    with time htime
  unfold flatStep
  apply Real.smoothTransition.zero_of_nonpos
  norm_num at htime ⊢
  linarith

theorem flatStep_eventuallyEq_one :
    flatStep =ᶠ[𝓝 (1 : ℝ)] fun _ => 1 := by
  filter_upwards [Ioi_mem_nhds (show (2 / 3 : ℝ) < 1 by norm_num)]
    with time htime
  unfold flatStep
  apply Real.smoothTransition.one_of_one_le
  norm_num at htime ⊢
  linarith

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem norm_curveVelocity_geodesic_comp
    (p : M) (velocity : TangentSpace I p)
    (parameter : ℝ → ℝ) (time : ℝ)
    (hparameter : ContDiffAt ℝ 1 parameter time) :
    ‖curveVelocity (I := I)
        (fun current =>
          geodesic (I := I) (M := M) p velocity (parameter current))
        time‖ =
      |deriv parameter time| * ‖velocity‖ := by
  let curve := geodesic (I := I) (M := M) p velocity
  have hcurve :
      ContMDiffAt 𝓘(ℝ, ℝ) I 1
        (fun current => curve (parameter current)) time :=
    (geodesic_contMDiff_two
      (I := I) (M := M) p velocity).contMDiffAt.of_le (by norm_num)
      |>.comp time hparameter.contMDiffAt
  have houter :
      MDifferentiableAt 𝓘(ℝ, ℝ) I curve (parameter time) :=
    ((geodesic_contMDiff_two
      (I := I) (M := M) p velocity) (parameter time)).mdifferentiableAt
        (by norm_num)
  have hinner :
      MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) parameter time :=
    hparameter.contMDiffAt.mdifferentiableAt (by norm_num)
  have hcomp :=
    mfderiv_comp_apply time houter hinner (1 : ℝ)
  have hfunctions :
      curve ∘ parameter =
        fun current =>
          geodesic (I := I) (M := M) p velocity (parameter current) :=
    rfl
  rw [mfderiv_congr hfunctions] at hcomp
  have hparameterDerivative :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) parameter time 1 =
        deriv parameter time :=
    mfderiv_modelWithCornersSelf_apply_one parameter time
  have hcurveVelocity :
      mfderiv 𝓘(ℝ, ℝ) I
          (fun current =>
            geodesic (I := I) (M := M) p velocity (parameter current))
          time 1 =
        curveVelocity (I := I)
          (fun current =>
            geodesic (I := I) (M := M) p velocity (parameter current))
          time :=
    mfderiv_apply_one_eq_curveVelocity_of_contMDiffAt
      (I := I) _ time hcurve
  have hcomp' :
      curveVelocity (I := I)
          (fun current =>
            geodesic (I := I) (M := M) p velocity (parameter current))
          time =
        mfderiv 𝓘(ℝ, ℝ) I curve (parameter time)
          (deriv parameter time) := by
    calc
      curveVelocity (I := I)
          (fun current =>
            geodesic (I := I) (M := M) p velocity (parameter current))
          time =
          mfderiv 𝓘(ℝ, ℝ) I
            (fun current =>
              geodesic (I := I) (M := M) p velocity (parameter current))
            time 1 :=
        hcurveVelocity.symm
      _ = mfderiv 𝓘(ℝ, ℝ) I curve (parameter time)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) parameter time 1) :=
        hcomp
      _ = mfderiv 𝓘(ℝ, ℝ) I curve (parameter time)
          (deriv parameter time) :=
        congrArg
          (mfderiv 𝓘(ℝ, ℝ) I curve (parameter time))
          hparameterDerivative
  have hscaled :
      mfderiv 𝓘(ℝ, ℝ) I curve (parameter time)
          (deriv parameter time) =
        deriv parameter time •
          mfderiv 𝓘(ℝ, ℝ) I curve (parameter time) 1 := by
    have hinput :
        (deriv parameter time : TangentSpace 𝓘(ℝ, ℝ) time) =
          deriv parameter time •
            (1 : TangentSpace 𝓘(ℝ, ℝ) time) := by
      change deriv parameter time = deriv parameter time * 1
      ring
    calc
      mfderiv 𝓘(ℝ, ℝ) I curve (parameter time)
          (deriv parameter time) =
          mfderiv 𝓘(ℝ, ℝ) I curve (parameter time)
            (deriv parameter time •
              (1 : TangentSpace 𝓘(ℝ, ℝ) time)) :=
        congrArg
          (mfderiv 𝓘(ℝ, ℝ) I curve (parameter time))
          hinput
      _ = deriv parameter time •
          mfderiv 𝓘(ℝ, ℝ) I curve (parameter time) 1 :=
        (mfderiv 𝓘(ℝ, ℝ) I curve (parameter time)).map_smul
          (deriv parameter time)
          (1 : TangentSpace 𝓘(ℝ, ℝ) time)
  calc
    ‖curveVelocity (I := I)
        (fun current =>
          geodesic (I := I) (M := M) p velocity (parameter current))
        time‖ =
        ‖mfderiv 𝓘(ℝ, ℝ) I curve (parameter time)
          (deriv parameter time)‖ :=
      congrArg norm hcomp'
    _ =
        ‖deriv parameter time •
          mfderiv 𝓘(ℝ, ℝ) I curve (parameter time) 1‖ := by
      exact congrArg norm hscaled
    _ = |deriv parameter time| *
        ‖mfderiv 𝓘(ℝ, ℝ) I curve (parameter time) 1‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ = |deriv parameter time| * ‖velocity‖ := by
      rw [geodesic_mfderiv_one_norm
        (I := I) (M := M) p velocity (parameter time)]

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem curveVelocity_geodesic_comp
    (p : M) (velocity : TangentSpace I p)
    (parameter : ℝ → ℝ) (time : ℝ)
    (hparameter : ContDiffAt ℝ 1 parameter time) :
    curveVelocity (I := I)
        (fun current =>
          geodesic (I := I) (M := M) p velocity (parameter current))
        time =
      deriv parameter time •
        curveVelocity (I := I)
          (geodesic (I := I) (M := M) p velocity) (parameter time) := by
  let curve := geodesic (I := I) (M := M) p velocity
  have hcompSmooth :
      ContMDiffAt 𝓘(ℝ, ℝ) I 1
        (fun current => curve (parameter current)) time :=
    (geodesic_contMDiff_two
      (I := I) (M := M) p velocity).contMDiffAt.of_le (by norm_num)
      |>.comp time hparameter.contMDiffAt
  have hcurveSmooth :
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 curve (parameter time) :=
    (geodesic_contMDiff_two
      (I := I) (M := M) p velocity).contMDiffAt.of_le (by norm_num)
  have houter :
      MDifferentiableAt 𝓘(ℝ, ℝ) I curve (parameter time) :=
    hcurveSmooth.mdifferentiableAt (by norm_num)
  have hinner :
      MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) parameter time :=
    hparameter.contMDiffAt.mdifferentiableAt (by norm_num)
  have hchain :
      mfderiv 𝓘(ℝ, ℝ) I
          (fun current => curve (parameter current)) time 1 =
        mfderiv 𝓘(ℝ, ℝ) I curve (parameter time)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) parameter time 1) := by
    have hchainRaw :=
      mfderiv_comp_apply time houter hinner (1 : ℝ)
    have hfunctions :
        curve ∘ parameter =
          fun current => curve (parameter current) :=
      rfl
    rw [mfderiv_congr hfunctions] at hchainRaw
    exact hchainRaw
  have hparameterDerivative :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) parameter time 1 =
        deriv parameter time :=
    mfderiv_modelWithCornersSelf_apply_one parameter time
  have hinput :
      (deriv parameter time : TangentSpace 𝓘(ℝ, ℝ) time) =
        deriv parameter time •
          (1 : TangentSpace 𝓘(ℝ, ℝ) time) := by
    change deriv parameter time = deriv parameter time * 1
    ring
  calc
    curveVelocity (I := I)
        (fun current => curve (parameter current)) time =
        mfderiv 𝓘(ℝ, ℝ) I
          (fun current => curve (parameter current)) time 1 :=
      (mfderiv_apply_one_eq_curveVelocity_of_contMDiffAt
        (I := I) _ time hcompSmooth).symm
    _ = mfderiv 𝓘(ℝ, ℝ) I curve (parameter time)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) parameter time 1) :=
      hchain
    _ = mfderiv 𝓘(ℝ, ℝ) I curve (parameter time)
          (deriv parameter time) :=
      congrArg
        (mfderiv 𝓘(ℝ, ℝ) I curve (parameter time))
        hparameterDerivative
    _ = mfderiv 𝓘(ℝ, ℝ) I curve (parameter time)
          (deriv parameter time •
            (1 : TangentSpace 𝓘(ℝ, ℝ) time)) :=
      congrArg
        (mfderiv 𝓘(ℝ, ℝ) I curve (parameter time)) hinput
    _ = deriv parameter time •
        mfderiv 𝓘(ℝ, ℝ) I curve (parameter time) 1 :=
      (mfderiv 𝓘(ℝ, ℝ) I curve (parameter time)).map_smul
        (deriv parameter time)
        (1 : TangentSpace 𝓘(ℝ, ℝ) time)
    _ = deriv parameter time •
        curveVelocity (I := I) curve (parameter time) := by
      rw [mfderiv_apply_one_eq_curveVelocity_of_contMDiffAt
        (I := I) _ (parameter time) hcurveSmooth]

noncomputable def shortEdgePath (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(ShortEndpointPair.set (M := M) radius))
    (time : ℝ) : M :=
  let state :=
    ShortEndpointPair.tangentState
      (I := I) radius hradius hglobal endpoints
  expMap (I := I) (M := M) state.1 (flatStep time • state.2)

omit [CompleteSpace E] [Nonempty M] in
theorem shortEdgePath_zero (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(ShortEndpointPair.set (M := M) radius)) :
    shortEdgePath (I := I) radius hradius hglobal endpoints 0 =
      endpoints.1.1 := by
  rw [shortEdgePath, flatStep_zero, zero_smul, expMap_zero]
  exact ShortEndpointPair.tangentState_base
    (I := I) radius hradius hglobal endpoints

omit [CompleteSpace E] [Nonempty M] in
theorem shortEdgePath_one (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(ShortEndpointPair.set (M := M) radius)) :
    shortEdgePath (I := I) radius hradius hglobal endpoints 1 =
      endpoints.1.2 := by
  rw [shortEdgePath, flatStep_one, one_smul]
  exact ShortEndpointPair.tangentState_endpoint
    (I := I) radius hradius hglobal endpoints

omit [CompleteSpace E] [Nonempty M] in
theorem continuous_shortEdgePath (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M)) :
    Continuous
      (fun input : ↥(ShortEndpointPair.set (M := M) radius) × ℝ =>
        shortEdgePath (I := I) radius hradius hglobal input.1 input.2) := by
  let state :
      ↥(ShortEndpointPair.set (M := M) radius) × ℝ →
        TangentBundle I M :=
    fun input =>
      ShortEndpointPair.tangentState
        (I := I) radius hradius hglobal input.1
  let scaled :
      ↥(ShortEndpointPair.set (M := M) radius) × ℝ →
        TangentBundle I M :=
    fun input =>
      Submission.GeodesicFlow.fiberScale
        I (flatStep input.2) (state input)
  have hstate : Continuous state :=
    (ShortEndpointPair.continuous_tangentState
      (I := I) radius hradius hglobal).comp continuous_fst
  have hscaled : Continuous scaled := by
    exact (Submission.GeodesicFlow.fiberScale_joint_continuous I).comp
      (((flatStep_contDiff.continuous.comp continuous_snd).prodMk hstate))
  have hendpoint :
      Continuous (fun input =>
        (expMapEndpointPair (I := I) (M := M) (scaled input)).2) :=
    continuous_snd.comp
      ((expMapEndpointPair_continuous (I := I) (M := M)).comp hscaled)
  change Continuous (fun input :
      ↥(ShortEndpointPair.set (M := M) radius) × ℝ =>
    expMap (I := I) (M := M)
      (ShortEndpointPair.tangentState
        (I := I) radius hradius hglobal input.1).1
      (flatStep input.2 •
        (ShortEndpointPair.tangentState
          (I := I) radius hradius hglobal input.1).2)) at hendpoint
  simpa only [shortEdgePath] using hendpoint

omit [CompleteSpace E] [Nonempty M] in
theorem shortEdgePath_contMDiff_one (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(ShortEndpointPair.set (M := M) radius)) :
    ContMDiff 𝓘(ℝ, ℝ) I 1
      (shortEdgePath (I := I) radius hradius hglobal endpoints) := by
  let state :=
    ShortEndpointPair.tangentState
      (I := I) radius hradius hglobal endpoints
  have hlift :
      ContDiff ℝ 1 (fun time : ℝ => flatStep time • state.2) := by
    exact flatStep_contDiff.smul_const state.2
  have hexponential :
      ContMDiff 𝓘(ℝ, TangentSpace I state.1) I 1
        (fun tangent : TangentSpace I state.1 =>
          expMap (I := I) (M := M) state.1 tangent) :=
    (expMapFiber_contMDiff_two
      (I := I) (M := M) state.1).of_le (by norm_num)
  change ContMDiff 𝓘(ℝ, ℝ) I 1
    (fun time : ℝ =>
      expMap (I := I) (M := M) state.1
        (flatStep time • state.2))
  exact hexponential.comp hlift.contMDiff

omit [CompleteSpace E] [Nonempty M] in
theorem shortEdgePath_curveVelocity_norm (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(ShortEndpointPair.set (M := M) radius))
    (time : ℝ) :
    ‖curveVelocity (I := I)
        (shortEdgePath (I := I) radius hradius hglobal endpoints) time‖ =
      |deriv flatStep time| * dist endpoints.1.1 endpoints.1.2 := by
  let state :=
    ShortEndpointPair.tangentState
      (I := I) radius hradius hglobal endpoints
  have hpath :
      shortEdgePath (I := I) radius hradius hglobal endpoints =
        fun current =>
          geodesic (I := I) (M := M) state.1 state.2 (flatStep current) := by
    funext current
    change expMap (I := I) (M := M) state.1
        (flatStep current • state.2) =
      geodesic (I := I) (M := M) state.1 state.2 (flatStep current)
    rw [expMap_smul]
  rw [hpath,
    norm_curveVelocity_geodesic_comp
      (I := I) (M := M) state.1 state.2 flatStep time
        flatStep_contDiff.contDiffAt,
    ShortEndpointPair.tangentState_norm
      (I := I) radius hradius hglobal endpoints]

omit [CompleteSpace E] [Nonempty M] in
theorem shortEdgePath_speed_intervalIntegrable (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(ShortEndpointPair.set (M := M) radius)) :
    IntervalIntegrable
      (fun time =>
        ‖curveVelocity (I := I)
          (shortEdgePath (I := I) radius hradius hglobal endpoints) time‖)
      MeasureTheory.volume 0 1 := by
  have hspeed :
      (fun time =>
        ‖curveVelocity (I := I)
          (shortEdgePath (I := I) radius hradius hglobal endpoints) time‖) =
        fun time =>
          |deriv flatStep time| * dist endpoints.1.1 endpoints.1.2 := by
    funext time
    exact shortEdgePath_curveVelocity_norm
      (I := I) radius hradius hglobal endpoints time
  rw [hspeed]
  exact ((flatStep_contDiff.continuous_deriv (by norm_num)).abs.mul
    continuous_const).intervalIntegrable 0 1

omit [CompleteSpace E] [Nonempty M] in
theorem shortEdgePath_speed_integral (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(ShortEndpointPair.set (M := M) radius)) :
    (∫ time in (0 : ℝ)..1,
      ‖curveVelocity (I := I)
        (shortEdgePath (I := I) radius hradius hglobal endpoints) time‖) =
      dist endpoints.1.1 endpoints.1.2 := by
  let length := dist endpoints.1.1 endpoints.1.2
  have hspeed (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) :
      ‖curveVelocity (I := I)
          (shortEdgePath (I := I) radius hradius hglobal endpoints) time‖ =
        deriv flatStep time * length := by
    rw [shortEdgePath_curveVelocity_norm
      (I := I) radius hradius hglobal endpoints time,
      abs_of_nonneg (flatStep_deriv_nonneg htime)]
  calc
    (∫ time in (0 : ℝ)..1,
      ‖curveVelocity (I := I)
        (shortEdgePath (I := I) radius hradius hglobal endpoints) time‖) =
        ∫ time in (0 : ℝ)..1, deriv flatStep time * length := by
      apply intervalIntegral.integral_congr
      intro time htime
      exact hspeed time (by
        simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using htime)
    _ = (∫ time in (0 : ℝ)..1, deriv flatStep time) * length := by
      exact intervalIntegral.integral_mul_const length (deriv flatStep)
    _ = (flatStep 1 - flatStep 0) * length := by
      rw [intervalIntegral.integral_deriv_eq_sub'
        flatStep rfl
          (fun time _ => (hasDerivAt_flatStep time).differentiableAt)
          (flatStep_contDiff.continuous_deriv (by norm_num)).continuousOn]
    _ = dist endpoints.1.1 endpoints.1.2 := by
      rw [flatStep_one, flatStep_zero]
      dsimp only [length]
      ring

omit [CompleteSpace E] [Nonempty M] in
theorem shortEdgePath_curveVelocity_zero (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(ShortEndpointPair.set (M := M) radius))
    (time : ℝ) (htime : time = 0 ∨ time = 1) :
    curveVelocity (I := I)
      (shortEdgePath (I := I) radius hradius hglobal endpoints) time = 0 := by
  let state :=
    ShortEndpointPair.tangentState
      (I := I) radius hradius hglobal endpoints
  let lift : ℝ → TangentSpace I state.1 :=
    fun current => flatStep current • state.2
  have hlift : ContDiffAt ℝ 1 lift time := by
    exact flatStep_contDiff.contDiffAt.smul_const state.2
  have hvelocity :=
    LongHomotopy.curveVelocity_expMap_lift
      (I := I) (M := M) state.1 lift time hlift
  have hderiv : deriv lift time = 0 := by
    change deriv (fun current => flatStep current • state.2) time = 0
    rw [(hasDerivAt_flatStep time).smul_const state.2 |>.deriv]
    rcases htime with rfl | rfl
    · rw [flatStep_eventuallyEq_zero.deriv_eq]
      simp
    · rw [flatStep_eventuallyEq_one.deriv_eq]
      simp
  dsimp only [shortEdgePath]
  change curveVelocity (I := I)
      (fun current =>
        expMap (I := I) (M := M) state.1 (lift current)) time = 0
  rw [hvelocity, hderiv, map_zero]

omit [CompleteSpace E] [Nonempty M] in
theorem shortEdgePath_eventuallyEq_zero (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(ShortEndpointPair.set (M := M) radius)) :
    shortEdgePath (I := I) radius hradius hglobal endpoints =ᶠ[𝓝 (0 : ℝ)]
      fun _ => endpoints.1.1 := by
  filter_upwards [flatStep_eventuallyEq_zero] with time htime
  change expMap (I := I) (M := M)
      (ShortEndpointPair.tangentState
        (I := I) radius hradius hglobal endpoints).1
      (flatStep time •
        (ShortEndpointPair.tangentState
          (I := I) radius hradius hglobal endpoints).2) =
    endpoints.1.1
  rw [htime, zero_smul, expMap_zero]
  exact ShortEndpointPair.tangentState_base
    (I := I) radius hradius hglobal endpoints

omit [CompleteSpace E] [Nonempty M] in
theorem shortEdgePath_eventuallyEq_one (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(ShortEndpointPair.set (M := M) radius)) :
    shortEdgePath (I := I) radius hradius hglobal endpoints =ᶠ[𝓝 (1 : ℝ)]
      fun _ => endpoints.1.2 := by
  filter_upwards [flatStep_eventuallyEq_one] with time htime
  change expMap (I := I) (M := M)
      (ShortEndpointPair.tangentState
        (I := I) radius hradius hglobal endpoints).1
      (flatStep time •
        (ShortEndpointPair.tangentState
          (I := I) radius hradius hglobal endpoints).2) =
    endpoints.1.2
  rw [htime, one_smul]
  exact ShortEndpointPair.tangentState_endpoint
    (I := I) radius hradius hglobal endpoints

structure FlatPath (source target : M) where
  toFun : ℝ → M
  contMDiff_one : ContMDiff 𝓘(ℝ, ℝ) I 1 toFun
  eventually_source : toFun =ᶠ[𝓝 (0 : ℝ)] fun _ => source
  eventually_target : toFun =ᶠ[𝓝 (1 : ℝ)] fun _ => target

instance {source target : M} :
    CoeFun (FlatPath (I := I) source target) fun _ => ℝ → M :=
  ⟨FlatPath.toFun⟩

omit [CompleteSpace E] [Nonempty M] in
noncomputable def shortEdgeFlatPath (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(ShortEndpointPair.set (M := M) radius)) :
    FlatPath (I := I) endpoints.1.1 endpoints.1.2 where
  toFun := shortEdgePath (I := I) radius hradius hglobal endpoints
  contMDiff_one :=
    shortEdgePath_contMDiff_one
      (I := I) radius hradius hglobal endpoints
  eventually_source :=
    shortEdgePath_eventuallyEq_zero
      (I := I) radius hradius hglobal endpoints
  eventually_target :=
    shortEdgePath_eventuallyEq_one
      (I := I) radius hradius hglobal endpoints

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def FlatPath.joinFun {source middle target : M}
    (first : FlatPath (I := I) source middle)
    (second : FlatPath (I := I) middle target) : ℝ → M :=
  Set.piecewise (Iic (1 / 2 : ℝ))
    (fun time => first (2 * time))
    (fun time => second (2 * time - 1))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def FlatPath.join {source middle target : M}
    (first : FlatPath (I := I) source middle)
    (second : FlatPath (I := I) middle target) :
    FlatPath (I := I) source target := by
  let firstReparam : ℝ → M := fun time => first (2 * time)
  let secondReparam : ℝ → M := fun time => second (2 * time - 1)
  have hdouble : Continuous (fun time : ℝ => 2 * time) := by
    fun_prop
  have hshift : Continuous (fun time : ℝ => 2 * time - 1) := by
    fun_prop
  have hfirstReparam :
      ContMDiff 𝓘(ℝ, ℝ) I 1 firstReparam :=
    first.contMDiff_one.comp (by
      rw [contMDiff_iff_contDiff]
      fun_prop)
  have hsecondReparam :
      ContMDiff 𝓘(ℝ, ℝ) I 1 secondReparam :=
    second.contMDiff_one.comp (by
      rw [contMDiff_iff_contDiff]
      fun_prop)
  have hfirstMiddle :
      firstReparam =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ => middle := by
    have hnear :=
      first.eventually_target.comp_tendsto (by
        simpa using hdouble.tendsto (1 / 2 : ℝ) :
        Tendsto (fun time : ℝ => 2 * time)
          (𝓝 (1 / 2 : ℝ)) (𝓝 (1 : ℝ)))
    filter_upwards [hnear] with time htime
    simpa only [firstReparam, Function.comp_apply] using htime
  have hsecondMiddle :
      secondReparam =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ => middle := by
    have hnear :=
      second.eventually_source.comp_tendsto (by
        simpa using hshift.tendsto (1 / 2 : ℝ) :
        Tendsto (fun time : ℝ => 2 * time - 1)
          (𝓝 (1 / 2 : ℝ)) (𝓝 (0 : ℝ)))
    filter_upwards [hnear] with time htime
    simpa only [secondReparam, Function.comp_apply] using htime
  let joined : ℝ → M := first.joinFun second
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) I 1 joined := by
    exact ContMDiff.piecewise_Iic hfirstReparam hsecondReparam
      (hfirstMiddle.trans hsecondMiddle.symm)
  have hsource :
      joined =ᶠ[𝓝 (0 : ℝ)] fun _ => source := by
    have hfirstSource :
        firstReparam =ᶠ[𝓝 (0 : ℝ)] fun _ => source := by
      have hnear :=
        first.eventually_source.comp_tendsto (by
          simpa using hdouble.tendsto (0 : ℝ) :
          Tendsto (fun time : ℝ => 2 * time)
            (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)))
      filter_upwards [hnear] with time htime
      simpa only [firstReparam, Function.comp_apply] using htime
    filter_upwards
      [hfirstSource,
        eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)]
      with time htime htimeHalf
    rw [show joined time = firstReparam time by
      apply Set.piecewise_eq_of_mem
      exact htimeHalf.le]
    exact htime
  have htarget :
      joined =ᶠ[𝓝 (1 : ℝ)] fun _ => target := by
    have hsecondTarget :
        secondReparam =ᶠ[𝓝 (1 : ℝ)] fun _ => target := by
      have hshiftOne :
          Tendsto (fun time : ℝ => 2 * time - 1)
            (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ)) := by
        convert hshift.tendsto (1 : ℝ) using 1
        norm_num
      have hnear :=
        second.eventually_target.comp_tendsto hshiftOne
      filter_upwards [hnear] with time htime
      simpa only [secondReparam, Function.comp_apply] using htime
    filter_upwards
      [hsecondTarget,
        eventually_gt_nhds (show (1 / 2 : ℝ) < 1 by norm_num)]
      with time htime hhalfTime
    rw [show joined time = secondReparam time by
      apply Set.piecewise_eq_of_notMem
      exact not_le_of_gt hhalfTime]
    exact htime
  exact
    { toFun := first.joinFun second
      contMDiff_one := hsmooth
      eventually_source := hsource
      eventually_target := htarget }

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def FlatPath.joinAtFun {source middle target : M}
    (first : FlatPath (I := I) source middle)
    (second : FlatPath (I := I) middle target)
    (cut : ℝ) : ℝ → M :=
  Set.piecewise (Iic cut)
    (fun time => first (time / cut))
    (fun time => second ((time - cut) / (1 - cut)))

omit [CompleteSpace E] [Nonempty M] in
noncomputable def FlatPath.joinAt {source middle target : M}
    (first : FlatPath (I := I) source middle)
    (second : FlatPath (I := I) middle target)
    (cut : ℝ) (hcutPositive : 0 < cut) (hcutOne : cut < 1) :
    FlatPath (I := I) source target := by
  let firstReparam : ℝ → M := fun time => first (time / cut)
  let secondReparam : ℝ → M := fun time =>
    second ((time - cut) / (1 - cut))
  have hfirstAffine : Continuous (fun time : ℝ => time / cut) := by
    fun_prop
  have hsecondAffine :
      Continuous (fun time : ℝ => (time - cut) / (1 - cut)) := by
    fun_prop
  have hfirstReparam :
      ContMDiff 𝓘(ℝ, ℝ) I 1 firstReparam :=
    first.contMDiff_one.comp (by
      rw [contMDiff_iff_contDiff]
      fun_prop)
  have hsecondReparam :
      ContMDiff 𝓘(ℝ, ℝ) I 1 secondReparam :=
    second.contMDiff_one.comp (by
      rw [contMDiff_iff_contDiff]
      fun_prop)
  have hcutNe : cut ≠ 0 := ne_of_gt hcutPositive
  have honeCutNe : 1 - cut ≠ 0 := ne_of_gt (sub_pos.mpr hcutOne)
  have hfirstMiddle :
      firstReparam =ᶠ[𝓝 cut] fun _ => middle := by
    have hnear :=
      first.eventually_target.comp_tendsto (by
        have htendsto := hfirstAffine.tendsto cut
        simpa only [div_self hcutNe] using htendsto)
    filter_upwards [hnear] with time htime
    simpa only [firstReparam, Function.comp_apply] using htime
  have hsecondMiddle :
      secondReparam =ᶠ[𝓝 cut] fun _ => middle := by
    have hnear :=
      second.eventually_source.comp_tendsto (by
        have htendsto := hsecondAffine.tendsto cut
        simpa only [sub_self, zero_div] using htendsto)
    filter_upwards [hnear] with time htime
    simpa only [secondReparam, Function.comp_apply] using htime
  let joined : ℝ → M := first.joinAtFun second cut
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) I 1 joined :=
    ContMDiff.piecewise_Iic hfirstReparam hsecondReparam
      (hfirstMiddle.trans hsecondMiddle.symm)
  have hsource :
      joined =ᶠ[𝓝 (0 : ℝ)] fun _ => source := by
    have hfirstSource :
        firstReparam =ᶠ[𝓝 (0 : ℝ)] fun _ => source := by
      have hnear :=
        first.eventually_source.comp_tendsto (by
          have htendsto := hfirstAffine.tendsto 0
          simpa only [zero_div] using htendsto)
      filter_upwards [hnear] with time htime
      simpa only [firstReparam, Function.comp_apply] using htime
    filter_upwards
      [hfirstSource, eventually_lt_nhds hcutPositive]
      with time htime htimeCut
    rw [show joined time = firstReparam time by
      apply Set.piecewise_eq_of_mem
      exact htimeCut.le]
    exact htime
  have htarget :
      joined =ᶠ[𝓝 (1 : ℝ)] fun _ => target := by
    have hsecondTarget :
        secondReparam =ᶠ[𝓝 (1 : ℝ)] fun _ => target := by
      have hnear :=
        second.eventually_target.comp_tendsto (by
          have htendsto := hsecondAffine.tendsto 1
          simpa only [div_self honeCutNe] using htendsto)
      filter_upwards [hnear] with time htime
      simpa only [secondReparam, Function.comp_apply] using htime
    filter_upwards
      [hsecondTarget, eventually_gt_nhds hcutOne]
      with time htime hcutTime
    rw [show joined time = secondReparam time by
      apply Set.piecewise_eq_of_notMem
      exact not_le_of_gt hcutTime]
    exact htime
  exact
    { toFun := first.joinAtFun second cut
      contMDiff_one := hsmooth
      eventually_source := hsource
      eventually_target := htarget }

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem FlatPath.joinAt_apply_of_le {source middle target : M}
    (first : FlatPath (I := I) source middle)
    (second : FlatPath (I := I) middle target)
    (cut : ℝ) (hcutPositive : 0 < cut) (hcutOne : cut < 1)
    {time : ℝ} (htime : time ≤ cut) :
    first.joinAt second cut hcutPositive hcutOne time =
      first (time / cut) := by
  change first.joinAtFun second cut time = first (time / cut)
  unfold FlatPath.joinAtFun
  apply Set.piecewise_eq_of_mem
  exact Set.mem_Iic.mpr htime

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem FlatPath.joinAt_apply_of_lt {source middle target : M}
    (first : FlatPath (I := I) source middle)
    (second : FlatPath (I := I) middle target)
    (cut : ℝ) (hcutPositive : 0 < cut) (hcutOne : cut < 1)
    {time : ℝ} (htime : cut < time) :
    first.joinAt second cut hcutPositive hcutOne time =
      second ((time - cut) / (1 - cut)) := by
  change first.joinAtFun second cut time =
    second ((time - cut) / (1 - cut))
  unfold FlatPath.joinAtFun
  apply Set.piecewise_eq_of_notMem
  exact fun hmem => (not_le_of_gt htime) (Set.mem_Iic.mp hmem)

theorem FlatPath.joinAt_monotone
    {first middle last : ℝ}
    (left : FlatPath (I := 𝓘(ℝ, ℝ)) first middle)
    (right : FlatPath (I := 𝓘(ℝ, ℝ)) middle last)
    (hleft : Monotone left) (hright : Monotone right)
    (cut : ℝ) (hcutPositive : 0 < cut) (hcutOne : cut < 1) :
    Monotone (left.joinAt right cut hcutPositive hcutOne) := by
  intro source target hsourceTarget
  by_cases htargetCut : target ≤ cut
  · rw [left.joinAt_apply_of_le right cut hcutPositive hcutOne
        (hsourceTarget.trans htargetCut),
      left.joinAt_apply_of_le right cut hcutPositive hcutOne
        htargetCut]
    exact hleft
      ((div_le_div_iff_of_pos_right hcutPositive).2 hsourceTarget)
  · have hcutTarget : cut < target := lt_of_not_ge htargetCut
    by_cases hsourceCut : source ≤ cut
    · rw [left.joinAt_apply_of_le right cut hcutPositive hcutOne
          hsourceCut,
        left.joinAt_apply_of_lt right cut hcutPositive hcutOne
          hcutTarget]
      have hleftArgument : source / cut ≤ 1 :=
        (div_le_one hcutPositive).2 hsourceCut
      have hrightArgument :
          0 ≤ (target - cut) / (1 - cut) :=
        div_nonneg (sub_nonneg.mpr hcutTarget.le)
          (sub_nonneg.mpr hcutOne.le)
      calc
        left (source / cut) ≤ left 1 := hleft hleftArgument
        _ = middle := left.eventually_target.self_of_nhds
        _ = right 0 := right.eventually_source.self_of_nhds.symm
        _ ≤ right ((target - cut) / (1 - cut)) :=
          hright hrightArgument
    · have hcutSource : cut < source := lt_of_not_ge hsourceCut
      rw [left.joinAt_apply_of_lt right cut hcutPositive hcutOne
          hcutSource,
        left.joinAt_apply_of_lt right cut hcutPositive hcutOne
          hcutTarget]
      apply hright
      exact (div_le_div_iff_of_pos_right
        (sub_pos.mpr hcutOne)).2
          (sub_le_sub_right hsourceTarget cut)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem FlatPath.pathELength_joinAt {source middle target : M}
    (first : FlatPath (I := I) source middle)
    (second : FlatPath (I := I) middle target)
    (cut : ℝ) (hcutPositive : 0 < cut) (hcutOne : cut < 1) :
    Manifold.pathELength I
        (first.joinAt second cut hcutPositive hcutOne) 0 1 =
      Manifold.pathELength I first 0 1 +
        Manifold.pathELength I second 0 1 := by
  have hzeroCut : 0 ≤ cut := hcutPositive.le
  have hcutOneLe : cut ≤ 1 := hcutOne.le
  let firstReparam : ℝ → M := fun time => first (time / cut)
  let secondReparam : ℝ → M := fun time =>
    second ((time - cut) / (1 - cut))
  have hfirstCongr :
      Manifold.pathELength I
          (first.joinAt second cut hcutPositive hcutOne) 0 cut =
        Manifold.pathELength I firstReparam 0 cut := by
    apply Manifold.pathELength_congr
    intro time htime
    exact first.joinAt_apply_of_le
      second cut hcutPositive hcutOne htime.2
  have hsecondCongr :
      Manifold.pathELength I
          (first.joinAt second cut hcutPositive hcutOne) cut 1 =
        Manifold.pathELength I secondReparam cut 1 := by
    apply Manifold.pathELength_congr_Ioo
    intro time htime
    exact first.joinAt_apply_of_lt
      second cut hcutPositive hcutOne htime.1
  have hcutNe : cut ≠ 0 := ne_of_gt hcutPositive
  have honeCutPositive : 0 < 1 - cut := sub_pos.mpr hcutOne
  have honeCutNe : 1 - cut ≠ 0 := ne_of_gt honeCutPositive
  have hfirstReparam :
      Manifold.pathELength I firstReparam 0 cut =
        Manifold.pathELength I first 0 1 := by
    change Manifold.pathELength I
        (first.toFun ∘ fun time : ℝ => time / cut) 0 cut =
      Manifold.pathELength I first.toFun 0 1
    have hreparam := Manifold.pathELength_comp_of_monotoneOn
      (I := I) (γ := first.toFun) (f := fun time : ℝ => time / cut)
        (a := 0) (b := cut) hzeroCut
        (fun _ _ _ _ hle =>
          (div_le_div_iff_of_pos_right hcutPositive).2 hle)
        (by fun_prop)
        ((first.contMDiff_one.mdifferentiable
          (by norm_num)).mdifferentiableOn)
    simpa only [zero_div, div_self hcutNe] using hreparam
  have hsecondReparam :
      Manifold.pathELength I secondReparam cut 1 =
        Manifold.pathELength I second 0 1 := by
    change Manifold.pathELength I
        (second.toFun ∘
          fun time : ℝ => (time - cut) / (1 - cut)) cut 1 =
      Manifold.pathELength I second.toFun 0 1
    have hreparam := Manifold.pathELength_comp_of_monotoneOn
      (I := I) (γ := second.toFun)
        (f := fun time : ℝ => (time - cut) / (1 - cut))
        (a := cut) (b := 1) hcutOneLe
        (fun _ _ _ _ hle =>
          (div_le_div_iff_of_pos_right honeCutPositive).2
            (sub_le_sub_right hle cut))
        (by fun_prop)
        ((second.contMDiff_one.mdifferentiable
          (by norm_num)).mdifferentiableOn)
    simpa only [sub_self, zero_div, div_self honeCutNe] using hreparam
  have hadd :=
    Manifold.pathELength_add
      (I := I)
      (γ := first.joinAt second cut hcutPositive hcutOne)
      (a := 0) (b := cut) (c := 1) hzeroCut hcutOneLe
  rw [hfirstCongr, hsecondCongr, hfirstReparam, hsecondReparam] at hadd
  exact hadd.symm

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem FlatPath.pathELength_joinAt_left {source middle target : M}
    (first : FlatPath (I := I) source middle)
    (second : FlatPath (I := I) middle target)
    (cut : ℝ) (hcutPositive : 0 < cut) (hcutOne : cut < 1) :
    Manifold.pathELength I
        (first.joinAt second cut hcutPositive hcutOne) 0 cut =
      Manifold.pathELength I first 0 1 := by
  let firstReparam : ℝ → M := fun time => first (time / cut)
  have hcongr :
      Manifold.pathELength I
          (first.joinAt second cut hcutPositive hcutOne) 0 cut =
        Manifold.pathELength I firstReparam 0 cut := by
    apply Manifold.pathELength_congr
    intro time htime
    exact first.joinAt_apply_of_le
      second cut hcutPositive hcutOne htime.2
  have hcutNe : cut ≠ 0 := ne_of_gt hcutPositive
  have hreparam :
      Manifold.pathELength I firstReparam 0 cut =
        Manifold.pathELength I first 0 1 := by
    change Manifold.pathELength I
        (first.toFun ∘ fun time : ℝ => time / cut) 0 cut =
      Manifold.pathELength I first.toFun 0 1
    have hraw := Manifold.pathELength_comp_of_monotoneOn
      (I := I) (γ := first.toFun) (f := fun time : ℝ => time / cut)
      (a := 0) (b := cut) hcutPositive.le
      (fun _ _ _ _ hle =>
        (div_le_div_iff_of_pos_right hcutPositive).2 hle)
      (by fun_prop)
      ((first.contMDiff_one.mdifferentiable
        (by norm_num)).mdifferentiableOn)
    simpa only [zero_div, div_self hcutNe] using hraw
  exact hcongr.trans hreparam

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem FlatPath.pathELength_joinAt_right {source middle target : M}
    (first : FlatPath (I := I) source middle)
    (second : FlatPath (I := I) middle target)
    (cut : ℝ) (hcutPositive : 0 < cut) (hcutOne : cut < 1) :
    Manifold.pathELength I
        (first.joinAt second cut hcutPositive hcutOne) cut 1 =
      Manifold.pathELength I second 0 1 := by
  let secondReparam : ℝ → M := fun time =>
    second ((time - cut) / (1 - cut))
  have hcongr :
      Manifold.pathELength I
          (first.joinAt second cut hcutPositive hcutOne) cut 1 =
        Manifold.pathELength I secondReparam cut 1 := by
    apply Manifold.pathELength_congr_Ioo
    intro time htime
    exact first.joinAt_apply_of_lt
      second cut hcutPositive hcutOne htime.1
  have honeCutPositive : 0 < 1 - cut := sub_pos.mpr hcutOne
  have honeCutNe : 1 - cut ≠ 0 := ne_of_gt honeCutPositive
  have hreparam :
      Manifold.pathELength I secondReparam cut 1 =
        Manifold.pathELength I second 0 1 := by
    change Manifold.pathELength I
        (second.toFun ∘
          fun time : ℝ => (time - cut) / (1 - cut)) cut 1 =
      Manifold.pathELength I second.toFun 0 1
    have hraw := Manifold.pathELength_comp_of_monotoneOn
      (I := I) (γ := second.toFun)
      (f := fun time : ℝ => (time - cut) / (1 - cut))
      (a := cut) (b := 1) hcutOne.le
      (fun _ _ _ _ hle =>
        (div_le_div_iff_of_pos_right honeCutPositive).2
          (sub_le_sub_right hle cut))
      (by fun_prop)
      ((second.contMDiff_one.mdifferentiable
        (by norm_num)).mdifferentiableOn)
    simpa only [sub_self, zero_div, div_self honeCutNe] using hraw
  exact hcongr.trans hreparam

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem FlatPath.pathELength_joinAt_right_prefix
    {source middle target : M}
    (first : FlatPath (I := I) source middle)
    (second : FlatPath (I := I) middle target)
    (cut : ℝ) (hcutPositive : 0 < cut) (hcutOne : cut < 1)
    {time : ℝ} (hcutTime : cut ≤ time) (_htimeOne : time ≤ 1) :
    Manifold.pathELength I
        (first.joinAt second cut hcutPositive hcutOne) cut time =
      Manifold.pathELength I second 0
        ((time - cut) / (1 - cut)) := by
  let reparam : ℝ → ℝ := fun current =>
    (current - cut) / (1 - cut)
  have hcongr :
      Manifold.pathELength I
          (first.joinAt second cut hcutPositive hcutOne) cut time =
        Manifold.pathELength I (second.toFun ∘ reparam) cut time := by
    apply Manifold.pathELength_congr_Ioo
    intro current hcurrent
    exact first.joinAt_apply_of_lt
      second cut hcutPositive hcutOne hcurrent.1
  have honeCutPositive : 0 < 1 - cut := sub_pos.mpr hcutOne
  have hreparam :=
    Manifold.pathELength_comp_of_monotoneOn
      (I := I) (γ := second.toFun) (f := reparam)
      (a := cut) (b := time) hcutTime
      (fun _ _ _ _ hle =>
        (div_le_div_iff_of_pos_right honeCutPositive).2
          (sub_le_sub_right hle cut))
      (by fun_prop)
      ((second.contMDiff_one.mdifferentiable
        (by norm_num)).mdifferentiableOn)
  dsimp only [reparam] at hreparam
  rw [sub_self, zero_div] at hreparam
  exact hcongr.trans hreparam

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem FlatPath.pathELength_joinAt_right_suffix
    {source middle target : M}
    (first : FlatPath (I := I) source middle)
    (second : FlatPath (I := I) middle target)
    (cut : ℝ) (hcutPositive : 0 < cut) (hcutOne : cut < 1)
    {time : ℝ} (hcutTime : cut ≤ time) (htimeOne : time ≤ 1) :
    Manifold.pathELength I
        (first.joinAt second cut hcutPositive hcutOne) time 1 =
      Manifold.pathELength I second
        ((time - cut) / (1 - cut)) 1 := by
  let reparam : ℝ → ℝ := fun current =>
    (current - cut) / (1 - cut)
  have hcongr :
      Manifold.pathELength I
          (first.joinAt second cut hcutPositive hcutOne) time 1 =
        Manifold.pathELength I (second.toFun ∘ reparam) time 1 := by
    apply Manifold.pathELength_congr_Ioo
    intro current hcurrent
    exact first.joinAt_apply_of_lt
      second cut hcutPositive hcutOne
        (hcutTime.trans_lt hcurrent.1)
  have honeCutPositive : 0 < 1 - cut := sub_pos.mpr hcutOne
  have honeCutNe : 1 - cut ≠ 0 := ne_of_gt honeCutPositive
  have hreparam :=
    Manifold.pathELength_comp_of_monotoneOn
      (I := I) (γ := second.toFun) (f := reparam)
      (a := time) (b := 1) htimeOne
      (fun _ _ _ _ hle =>
        (div_le_div_iff_of_pos_right honeCutPositive).2
          (sub_le_sub_right hle cut))
      (by fun_prop)
      ((second.contMDiff_one.mdifferentiable
        (by norm_num)).mdifferentiableOn)
  dsimp only [reparam] at hreparam
  rw [div_self honeCutNe] at hreparam
  exact hcongr.trans hreparam

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem continuous_joinAt_family
    {P : Type*} [TopologicalSpace P]
    (first second : P → ℝ → M)
    (hfirst : Continuous (fun parameter : P × ℝ =>
      first parameter.1 parameter.2))
    (hsecond : Continuous (fun parameter : P × ℝ =>
      second parameter.1 parameter.2))
    (cut : P → ℝ) (hcut : Continuous cut)
    (hcutPositive : ∀ parameter, 0 < cut parameter)
    (hcutOne : ∀ parameter, cut parameter < 1)
    (hmiddle : ∀ parameter, first parameter 1 = second parameter 0) :
    Continuous (fun parameter : P × ℝ =>
      Set.piecewise
        {current : P × ℝ | current.2 ≤ cut current.1}
        (fun current =>
          first current.1 (current.2 / cut current.1))
        (fun current =>
          second current.1
            ((current.2 - cut current.1) / (1 - cut current.1)))
        parameter) := by
  let boundary : Set (P × ℝ) :=
    {parameter | parameter.2 ≤ cut parameter.1}
  have hleftArgument : Continuous (fun parameter : P × ℝ =>
      (parameter.1, parameter.2 / cut parameter.1)) :=
    continuous_fst.prodMk
      (continuous_snd.div (hcut.comp continuous_fst)
        (fun parameter => ne_of_gt (hcutPositive parameter.1)))
  have hrightArgument : Continuous (fun parameter : P × ℝ =>
      (parameter.1,
        (parameter.2 - cut parameter.1) /
          (1 - cut parameter.1))) :=
    continuous_fst.prodMk
      ((continuous_snd.sub (hcut.comp continuous_fst)).div
        (continuous_const.sub (hcut.comp continuous_fst))
        (fun parameter =>
          ne_of_gt (sub_pos.mpr (hcutOne parameter.1))))
  have hleft : Continuous (fun parameter : P × ℝ =>
      first parameter.1 (parameter.2 / cut parameter.1)) :=
    hfirst.comp hleftArgument
  have hright : Continuous (fun parameter : P × ℝ =>
      second parameter.1
        ((parameter.2 - cut parameter.1) /
          (1 - cut parameter.1))) :=
    hsecond.comp hrightArgument
  change Continuous (Set.piecewise boundary _ _)
  apply Continuous.piecewise
  · intro parameter hparameter
    have heq : parameter.2 = cut parameter.1 :=
      frontier_le_subset_eq continuous_snd
        (hcut.comp continuous_fst) hparameter
    rw [heq, div_self (ne_of_gt (hcutPositive parameter.1)),
      sub_self, zero_div]
    exact hmiddle parameter.1
  · exact hleft
  · exact hright

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem FlatPath.join_apply_of_le {source middle target : M}
    (first : FlatPath (I := I) source middle)
    (second : FlatPath (I := I) middle target)
    {time : ℝ} (htime : time ≤ 1 / 2) :
    first.join second time = first (2 * time) := by
  change first.joinFun second time = first (2 * time)
  unfold FlatPath.joinFun
  apply Set.piecewise_eq_of_mem
  exact Set.mem_Iic.mpr htime

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem FlatPath.join_apply_of_lt {source middle target : M}
    (first : FlatPath (I := I) source middle)
    (second : FlatPath (I := I) middle target)
    {time : ℝ} (htime : 1 / 2 < time) :
    first.join second time = second (2 * time - 1) := by
  change first.joinFun second time = second (2 * time - 1)
  unfold FlatPath.joinFun
  apply Set.piecewise_eq_of_notMem
  exact fun hmem => (not_le_of_gt htime) (Set.mem_Iic.mp hmem)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem FlatPath.pathELength_join {source middle target : M}
    (first : FlatPath (I := I) source middle)
    (second : FlatPath (I := I) middle target) :
    Manifold.pathELength I (first.join second) 0 1 =
      Manifold.pathELength I first 0 1 +
        Manifold.pathELength I second 0 1 := by
  let half : ℝ := 1 / 2
  have hzeroHalf : 0 ≤ half := by
    dsimp only [half]
    norm_num
  have hhalfOne : half ≤ 1 := by
    dsimp only [half]
    norm_num
  have hdoubleHalf : 2 * half = 1 := by
    dsimp only [half]
    norm_num
  have hshiftHalf : 2 * half - 1 = 0 := by
    rw [hdoubleHalf, sub_self]
  let firstReparam : ℝ → M := fun time => first (2 * time)
  let secondReparam : ℝ → M := fun time => second (2 * time - 1)
  have hfirstCongr :
      Manifold.pathELength I (first.join second) 0 half =
        Manifold.pathELength I firstReparam 0 half := by
    apply Manifold.pathELength_congr
    intro time htime
    exact first.join_apply_of_le second htime.2
  have hsecondCongr :
      Manifold.pathELength I (first.join second) half 1 =
        Manifold.pathELength I secondReparam half 1 := by
    apply Manifold.pathELength_congr_Ioo
    intro time htime
    exact first.join_apply_of_lt second htime.1
  have hfirstReparam :
      Manifold.pathELength I firstReparam 0 half =
        Manifold.pathELength I first 0 1 := by
    change Manifold.pathELength I
        (first.toFun ∘ fun time : ℝ => 2 * time) 0 half =
      Manifold.pathELength I first.toFun 0 1
    have hreparam := Manifold.pathELength_comp_of_monotoneOn
      (I := I) (γ := first.toFun) (f := fun time : ℝ => 2 * time)
        (a := 0) (b := half) hzeroHalf
        (fun _ _ _ _ hle => by linarith)
        (by fun_prop)
        ((first.contMDiff_one.mdifferentiable
          (by norm_num)).mdifferentiableOn)
    rw [mul_zero, hdoubleHalf] at hreparam
    exact hreparam
  have hsecondReparam :
      Manifold.pathELength I secondReparam half 1 =
        Manifold.pathELength I second 0 1 := by
    change Manifold.pathELength I
        (second.toFun ∘ fun time : ℝ => 2 * time - 1) half 1 =
      Manifold.pathELength I second.toFun 0 1
    have hreparam := Manifold.pathELength_comp_of_monotoneOn
      (I := I) (γ := second.toFun)
        (f := fun time : ℝ => 2 * time - 1)
        (a := half) (b := 1) hhalfOne
        (fun _ _ _ _ hle => by linarith)
        (by fun_prop)
        ((second.contMDiff_one.mdifferentiable
          (by norm_num)).mdifferentiableOn)
    rw [hshiftHalf] at hreparam
    norm_num at hreparam
    exact hreparam
  have hadd :=
    Manifold.pathELength_add
      (I := I) (γ := first.join second) (a := 0) (b := half) (c := 1)
        hzeroHalf hhalfOne
  rw [hfirstCongr, hsecondCongr, hfirstReparam, hsecondReparam] at hadd
  exact hadd.symm

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Nonempty M] [I.Boundaryless] [IsRiemannianManifold I M] in
theorem FlatPath.speed_continuous {source target : M}
    (path : FlatPath (I := I) source target) :
    Continuous (fun time =>
      ‖curveVelocity (I := I) path time‖) := by
  let sourceStatePath : ℝ → TangentBundle 𝓘(ℝ, ℝ) ℝ := fun time =>
    ⟨time, (1 : ℝ)⟩
  have hsourceStatePath : Continuous sourceStatePath := by
    have hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1
        sourceStatePath := by
      set_option backward.isDefEq.respectTransparency false in
        rw [contMDiff_vectorSpace_iff_contDiff]
      exact contDiff_const
    exact hsmooth.continuous
  have htangentMap : Continuous
      (tangentMap 𝓘(ℝ, ℝ) I path) :=
    path.contMDiff_one.continuous_tangentMap (by norm_num)
  have hnorm : Continuous (fun time =>
      ‖(tangentMap 𝓘(ℝ, ℝ) I path (sourceStatePath time)).2‖) :=
    (tangentNorm_continuous (I := I) (M := M)).comp
      (htangentMap.comp hsourceStatePath)
  apply hnorm.congr
  intro time
  change ‖mfderiv 𝓘(ℝ, ℝ) I path time 1‖ =
    ‖curveVelocity (I := I) path time‖
  rw [mfderiv_apply_one_eq_curveVelocity_of_contMDiffAt
    (I := I) path time (path.contMDiff_one time)]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Nonempty M] [I.Boundaryless] [IsRiemannianManifold I M] in
theorem FlatPath.speed_intervalIntegrable {source target : M}
    (path : FlatPath (I := I) source target) :
    IntervalIntegrable
      (fun time => ‖curveVelocity (I := I) path time‖)
      MeasureTheory.volume 0 1 :=
  path.speed_continuous.intervalIntegrable 0 1

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Nonempty M] [I.Boundaryless] [IsRiemannianManifold I M] in
theorem FlatPath.pathELength_eq_ofReal_speed_integral
    {source target : M}
    (path : FlatPath (I := I) source target) :
    Manifold.pathELength I path 0 1 =
      ENNReal.ofReal
        (∫ time in (0 : ℝ)..1,
          ‖curveVelocity (I := I) path time‖) := by
  let speed : ℝ → ℝ := fun time =>
    ‖curveVelocity (I := I) path time‖
  have hspeedContinuous : Continuous speed :=
    path.speed_continuous
  have hspeedIntegrableOn :
      MeasureTheory.IntegrableOn speed (Icc (0 : ℝ) 1) :=
    hspeedContinuous.integrableOn_Icc
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  calc
    (∫⁻ time in Icc (0 : ℝ) 1,
        ‖mfderiv 𝓘(ℝ, ℝ) I path time 1‖ₑ) =
        ∫⁻ time in Icc (0 : ℝ) 1, ‖speed time‖ₑ := by
      apply MeasureTheory.setLIntegral_congr_fun measurableSet_Icc
      intro time _
      change ‖mfderiv 𝓘(ℝ, ℝ) I path time 1‖ₑ =
        ‖speed time‖ₑ
      rw [← ofReal_norm, ← ofReal_norm,
        mfderiv_apply_one_eq_curveVelocity_of_contMDiffAt
          (I := I) path time (path.contMDiff_one time)]
      apply congrArg ENNReal.ofReal
      exact (Real.norm_of_nonneg (norm_nonneg _)).symm
    _ = ENNReal.ofReal
        (∫ time in Icc (0 : ℝ) 1, speed time) := by
      rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm
        hspeedIntegrableOn]
      apply congrArg ENNReal.ofReal
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc
        fun time _ => Real.norm_of_nonneg (norm_nonneg _)
    _ = ENNReal.ofReal
        (∫ time in (0 : ℝ)..1, speed time) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Nonempty M] [I.Boundaryless] [IsRiemannianManifold I M] in
theorem FlatPath.pathELength_eq_ofReal_speed_integral_between
    {source target : M}
    (path : FlatPath (I := I) source target)
    {first last : ℝ} (hfirstLast : first ≤ last) :
    Manifold.pathELength I path first last =
      ENNReal.ofReal
        (∫ time in first..last,
          ‖curveVelocity (I := I) path time‖) := by
  let speed : ℝ → ℝ := fun time =>
    ‖curveVelocity (I := I) path time‖
  have hspeedContinuous : Continuous speed :=
    path.speed_continuous
  have hspeedIntegrableOn :
      MeasureTheory.IntegrableOn speed (Icc first last) :=
    hspeedContinuous.integrableOn_Icc
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  calc
    (∫⁻ time in Icc first last,
        ‖mfderiv 𝓘(ℝ, ℝ) I path time 1‖ₑ) =
        ∫⁻ time in Icc first last, ‖speed time‖ₑ := by
      apply MeasureTheory.setLIntegral_congr_fun measurableSet_Icc
      intro time _
      change ‖mfderiv 𝓘(ℝ, ℝ) I path time 1‖ₑ =
        ‖speed time‖ₑ
      rw [← ofReal_norm, ← ofReal_norm,
        mfderiv_apply_one_eq_curveVelocity_of_contMDiffAt
          (I := I) path time (path.contMDiff_one time)]
      apply congrArg ENNReal.ofReal
      exact (Real.norm_of_nonneg (norm_nonneg _)).symm
    _ = ENNReal.ofReal
        (∫ time in Icc first last, speed time) := by
      rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm
        hspeedIntegrableOn]
      apply congrArg ENNReal.ofReal
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc
        fun time _ => Real.norm_of_nonneg (norm_nonneg _)
    _ = ENNReal.ofReal
        (∫ time in first..last, speed time) := by
      rw [intervalIntegral.integral_of_le hfirstLast,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Nonempty M] [I.Boundaryless] in
theorem FlatPath.dist_le_speed_integral
    {source target : M}
    (path : FlatPath (I := I) source target)
    {first last : ℝ} (hfirstLast : first ≤ last) :
    dist (path first) (path last) ≤
      ∫ time in first..last,
        ‖curveVelocity (I := I) path time‖ := by
  have hlength :=
    Manifold.riemannianEDist_le_pathELength
      (I := I) (x := path first) (y := path last)
      path.contMDiff_one.contMDiffOn rfl rfl hfirstLast
  have hintegralNonnegative :
      0 ≤ ∫ time in first..last,
        ‖curveVelocity (I := I) path time‖ :=
    intervalIntegral.integral_nonneg hfirstLast
      fun time _ => norm_nonneg _
  rw [← IsRiemannianManifold.out, edist_dist,
    path.pathELength_eq_ofReal_speed_integral_between hfirstLast]
    at hlength
  exact (ENNReal.ofReal_le_ofReal_iff hintegralNonnegative).mp hlength

omit [CompleteSpace E] [Nonempty M] in
noncomputable def FlatPath.prefix {source target : M}
    (path : FlatPath (I := I) source target) (cut : ℝ) :
    FlatPath (I := I) source (path cut) where
  toFun := fun time => path (cut * flatStep time)
  contMDiff_one :=
    path.contMDiff_one.comp (by
      rw [contMDiff_iff_contDiff]
      exact contDiff_const.mul flatStep_contDiff)
  eventually_source := by
    have hsource : path 0 = source :=
      path.eventually_source.self_of_nhds
    filter_upwards [flatStep_eventuallyEq_zero] with time htime
    rw [htime, mul_zero, hsource]
  eventually_target := by
    filter_upwards [flatStep_eventuallyEq_one] with time htime
    rw [htime, mul_one]

theorem FlatPath.prefix_monotone
    {first last : ℝ}
    (path : FlatPath (I := 𝓘(ℝ, ℝ)) first last)
    (hpath : Monotone path)
    {cut : ℝ} (hcut : 0 ≤ cut) :
    Monotone (path.prefix cut) := by
  intro source target hsourceTarget
  apply hpath
  exact mul_le_mul_of_nonneg_left
    (flatStep_monotone hsourceTarget) hcut

omit [CompleteSpace E] [Nonempty M] in
noncomputable def FlatPath.reverseSuffix {source target : M}
    (path : FlatPath (I := I) source target) (cut : ℝ) :
    FlatPath (I := I) target (path cut) where
  toFun := fun time =>
    path (1 - (1 - cut) * flatStep time)
  contMDiff_one :=
    path.contMDiff_one.comp (by
      rw [contMDiff_iff_contDiff]
      exact contDiff_const.sub
        (contDiff_const.mul flatStep_contDiff))
  eventually_source := by
    have htarget : path 1 = target :=
      path.eventually_target.self_of_nhds
    filter_upwards [flatStep_eventuallyEq_zero] with time htime
    rw [htime, mul_zero, sub_zero, htarget]
  eventually_target := by
    filter_upwards [flatStep_eventuallyEq_one] with time htime
    rw [htime, mul_one]
    congr 2
    ring

noncomputable def FlatPath.reverseFromLast
    {first last : ℝ}
    (path : FlatPath (I := 𝓘(ℝ, ℝ)) first last)
    (cut : ℝ) :
    FlatPath (I := 𝓘(ℝ, ℝ)) 0 (last - path cut) where
  toFun := fun time =>
    last - path (1 - (1 - cut) * flatStep time)
  contMDiff_one := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_const.sub
      (path.contMDiff_one.contDiff.comp
        (contDiff_const.sub
          (contDiff_const.mul flatStep_contDiff)))
  eventually_source := by
    have htarget : path 1 = last :=
      path.eventually_target.self_of_nhds
    filter_upwards [flatStep_eventuallyEq_zero] with time htime
    rw [htime, mul_zero, sub_zero, htarget, sub_self]
  eventually_target := by
    filter_upwards [flatStep_eventuallyEq_one] with time htime
    rw [htime, mul_one]
    congr 2
    ring

theorem FlatPath.reverseFromLast_monotone
    {first last : ℝ}
    (path : FlatPath (I := 𝓘(ℝ, ℝ)) first last)
    (hpath : Monotone path)
    {cut : ℝ} (hcut : cut ≤ 1) :
    Monotone (path.reverseFromLast cut) := by
  intro source target hsourceTarget
  change
    last - path (1 - (1 - cut) * flatStep source) ≤
      last - path (1 - (1 - cut) * flatStep target)
  apply sub_le_sub_left
  apply hpath
  exact sub_le_sub_left
    (mul_le_mul_of_nonneg_left
      (flatStep_monotone hsourceTarget)
      (sub_nonneg.mpr hcut)) 1

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem FlatPath.pathELength_prefix {source target : M}
    (path : FlatPath (I := I) source target) {cut : ℝ}
    (hcut : 0 ≤ cut) :
    Manifold.pathELength I (path.prefix cut) 0 1 =
      Manifold.pathELength I path 0 cut := by
  let reparam : ℝ → ℝ := fun time => cut * flatStep time
  change Manifold.pathELength I (path.toFun ∘ reparam) 0 1 =
    Manifold.pathELength I path.toFun 0 cut
  have hreparam :=
    Manifold.pathELength_comp_of_monotoneOn
      (I := I) (γ := path.toFun) (f := reparam)
      (a := 0) (b := 1) (by norm_num)
      (fun first hfirst last hlast hfirstLast => by
        dsimp only [reparam]
        exact mul_le_mul_of_nonneg_left
          (flatStep_monotone hfirstLast) hcut)
      ((contDiff_const.mul flatStep_contDiff).differentiable
        (by norm_num) |>.differentiableOn)
      ((path.contMDiff_one.mdifferentiable
        (by norm_num)).mdifferentiableOn)
  dsimp only [reparam] at hreparam
  rw [flatStep_zero, flatStep_one, mul_zero, mul_one] at hreparam
  exact hreparam

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem FlatPath.pathELength_reverseSuffix {source target : M}
    (path : FlatPath (I := I) source target) {cut : ℝ}
    (hcut : cut ≤ 1) :
    Manifold.pathELength I (path.reverseSuffix cut) 0 1 =
      Manifold.pathELength I path cut 1 := by
  let reparam : ℝ → ℝ := fun time =>
    1 - (1 - cut) * flatStep time
  change Manifold.pathELength I (path.toFun ∘ reparam) 0 1 =
    Manifold.pathELength I path.toFun cut 1
  have hcoefficient : 0 ≤ 1 - cut := sub_nonneg.mpr hcut
  have hreparam :=
    Manifold.pathELength_comp_of_antitoneOn
      (I := I) (γ := path.toFun) (f := reparam)
      (a := 0) (b := 1) (by norm_num)
      (fun first hfirst last hlast hfirstLast => by
        dsimp only [reparam]
        have hmul : (1 - cut) * flatStep first ≤
            (1 - cut) * flatStep last :=
          mul_le_mul_of_nonneg_left
            (flatStep_monotone hfirstLast) hcoefficient
        linarith)
      ((contDiff_const.sub
        (contDiff_const.mul flatStep_contDiff)).differentiable
          (by norm_num) |>.differentiableOn)
      ((path.contMDiff_one.mdifferentiable
        (by norm_num)).mdifferentiableOn)
  dsimp only [reparam] at hreparam
  rw [flatStep_zero, flatStep_one, mul_zero, sub_zero, mul_one] at hreparam
  have hcutIdentity : 1 - (1 - cut) = cut := by ring
  simpa only [hcutIdentity] using hreparam

structure BasedFlatPathFamily (base : M) where
  path : unitInterval → FlatPath (I := I) base base
  continuous_eval : Continuous (fun parameter : unitInterval × ℝ =>
    path parameter.1 parameter.2)

namespace BasedFlatPathFamily

omit [CompleteSpace E] [Nonempty M] in
noncomputable def firstFamily {base : M}
    (family : BasedFlatPathFamily (I := I) base)
    (cut : unitInterval → ℝ) :
    unitInterval → ℝ → M :=
  fun parameter => family.path parameter |>.prefix (cut parameter)

omit [CompleteSpace E] [Nonempty M] in
noncomputable def secondFamily {base : M}
    (family : BasedFlatPathFamily (I := I) base)
    (cut : unitInterval → ℝ) :
    unitInterval → ℝ → M :=
  fun parameter => family.path parameter |>.reverseSuffix (cut parameter)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem continuous_firstFamily {base : M}
    (family : BasedFlatPathFamily (I := I) base)
    (cut : unitInterval → ℝ) (hcut : Continuous cut) :
    Continuous (fun parameter : unitInterval × unitInterval =>
      family.firstFamily cut parameter.2 parameter.1) := by
  let argument : unitInterval × unitInterval → unitInterval × ℝ :=
    fun parameter =>
      (parameter.2, cut parameter.2 * flatStep parameter.1)
  have hargument : Continuous argument :=
    continuous_snd.prodMk
      ((hcut.comp continuous_snd).mul
        (flatStep_contDiff.continuous.comp
          (continuous_subtype_val.comp continuous_fst)))
  exact family.continuous_eval.comp hargument

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem continuous_secondFamily {base : M}
    (family : BasedFlatPathFamily (I := I) base)
    (cut : unitInterval → ℝ) (hcut : Continuous cut) :
    Continuous (fun parameter : unitInterval × unitInterval =>
      family.secondFamily cut parameter.2 parameter.1) := by
  let argument : unitInterval × unitInterval → unitInterval × ℝ :=
    fun parameter =>
      (parameter.2,
        1 - (1 - cut parameter.2) * flatStep parameter.1)
  have hargument : Continuous argument :=
    continuous_snd.prodMk
      (continuous_const.sub
        ((continuous_const.sub (hcut.comp continuous_snd)).mul
          (flatStep_contDiff.continuous.comp
            (continuous_subtype_val.comp continuous_fst))))
  exact family.continuous_eval.comp hargument

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem firstFamily_zero {base : M}
    (family : BasedFlatPathFamily (I := I) base)
    (cut : unitInterval → ℝ) (parameter : unitInterval) :
    family.firstFamily cut parameter 0 = base := by
  change family.path parameter (cut parameter * flatStep 0) = base
  rw [flatStep_zero, mul_zero]
  exact (family.path parameter).eventually_source.self_of_nhds

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem secondFamily_zero {base : M}
    (family : BasedFlatPathFamily (I := I) base)
    (cut : unitInterval → ℝ) (parameter : unitInterval) :
    family.secondFamily cut parameter 0 = base := by
  change family.path parameter
    (1 - (1 - cut parameter) * flatStep 0) = base
  rw [flatStep_zero, mul_zero, sub_zero]
  exact (family.path parameter).eventually_target.self_of_nhds

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem firstFamily_contMDiff_one {base : M}
    (family : BasedFlatPathFamily (I := I) base)
    (cut : unitInterval → ℝ) (parameter : unitInterval) :
    ContMDiff 𝓘(ℝ, ℝ) I 1 (family.firstFamily cut parameter) :=
  ((family.path parameter).prefix (cut parameter)).contMDiff_one

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem secondFamily_contMDiff_one {base : M}
    (family : BasedFlatPathFamily (I := I) base)
    (cut : unitInterval → ℝ) (parameter : unitInterval) :
    ContMDiff 𝓘(ℝ, ℝ) I 1 (family.secondFamily cut parameter) :=
  ((family.path parameter).reverseSuffix (cut parameter)).contMDiff_one

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Nonempty M] [I.Boundaryless] [IsRiemannianManifold I M] in
theorem firstFamily_intervalIntegrable {base : M}
    (family : BasedFlatPathFamily (I := I) base)
    (cut : unitInterval → ℝ) (parameter : unitInterval) :
    IntervalIntegrable
      (fun time => ‖curveVelocity (I := I)
        (family.firstFamily cut parameter) time‖)
      MeasureTheory.volume 0 1 :=
  ((family.path parameter).prefix
    (cut parameter)).speed_intervalIntegrable

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Nonempty M] [I.Boundaryless] [IsRiemannianManifold I M] in
theorem secondFamily_intervalIntegrable {base : M}
    (family : BasedFlatPathFamily (I := I) base)
    (cut : unitInterval → ℝ) (parameter : unitInterval) :
    IntervalIntegrable
      (fun time => ‖curveVelocity (I := I)
        (family.secondFamily cut parameter) time‖)
      MeasureTheory.volume 0 1 :=
  ((family.path parameter).reverseSuffix
    (cut parameter)).speed_intervalIntegrable

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem families_endpoint_eq {base : M}
    (family : BasedFlatPathFamily (I := I) base)
    (cut : unitInterval → ℝ) (parameter : unitInterval) :
    family.firstFamily cut parameter 1 =
      family.secondFamily cut parameter 1 := by
  change family.path parameter (cut parameter * flatStep 1) =
    family.path parameter
      (1 - (1 - cut parameter) * flatStep 1)
  rw [flatStep_one, mul_one]
  congr 2
  ring

structure BalancedCut {base : M}
    (family : BasedFlatPathFamily (I := I) base) where
  cut : unitInterval → ℝ
  continuous_cut : Continuous cut
  cut_nonneg : ∀ parameter, 0 ≤ cut parameter
  cut_le_one : ∀ parameter, cut parameter ≤ 1
  prefix_lt : ∀ parameter,
    Manifold.pathELength I (family.path parameter) 0 (cut parameter) <
      ENNReal.ofReal (Real.pi / 2)
  suffix_lt : ∀ parameter,
    Manifold.pathELength I (family.path parameter) (cut parameter) 1 <
      ENNReal.ofReal (Real.pi / 2)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Nonempty M] [I.Boundaryless] [IsRiemannianManifold I M] in
theorem BalancedCut.first_speed_lt {base : M}
    {family : BasedFlatPathFamily (I := I) base}
    (balanced : BalancedCut (I := I) family)
    (parameter : unitInterval) :
    (∫ time in (0 : ℝ)..1,
      ‖curveVelocity (I := I)
        (family.firstFamily balanced.cut parameter) time‖) <
      Real.pi / 2 := by
  let firstPath : FlatPath (I := I) base
      (family.path parameter (balanced.cut parameter)) :=
    (family.path parameter).prefix (balanced.cut parameter)
  change (∫ time in (0 : ℝ)..1,
      ‖curveVelocity (I := I) firstPath time‖) <
    Real.pi / 2
  have hlength :
      Manifold.pathELength I firstPath 0 1 =
        ENNReal.ofReal
          (∫ time in (0 : ℝ)..1,
            ‖curveVelocity (I := I) firstPath time‖) :=
    firstPath.pathELength_eq_ofReal_speed_integral
  rw [(family.path parameter).pathELength_prefix
    (balanced.cut_nonneg parameter)] at hlength
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp
  rw [← hlength]
  exact balanced.prefix_lt parameter

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Nonempty M] [I.Boundaryless] [IsRiemannianManifold I M] in
theorem BalancedCut.second_speed_lt {base : M}
    {family : BasedFlatPathFamily (I := I) base}
    (balanced : BalancedCut (I := I) family)
    (parameter : unitInterval) :
    (∫ time in (0 : ℝ)..1,
      ‖curveVelocity (I := I)
        (family.secondFamily balanced.cut parameter) time‖) <
      Real.pi / 2 := by
  let secondPath : FlatPath (I := I) base
      (family.path parameter (balanced.cut parameter)) :=
    (family.path parameter).reverseSuffix (balanced.cut parameter)
  change (∫ time in (0 : ℝ)..1,
      ‖curveVelocity (I := I) secondPath time‖) <
    Real.pi / 2
  have hlength :
      Manifold.pathELength I secondPath 0 1 =
        ENNReal.ofReal
          (∫ time in (0 : ℝ)..1,
            ‖curveVelocity (I := I) secondPath time‖) :=
    secondPath.pathELength_eq_ofReal_speed_integral
  rw [(family.path parameter).pathELength_reverseSuffix
    (balanced.cut_le_one parameter)] at hlength
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp
  rw [← hlength]
  exact balanced.suffix_lt parameter

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem obstruct
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) (base : M)
    (family : BasedFlatPathFamily (I := I) base)
    (cut : unitInterval → ℝ) (hcut : Continuous cut)
    (hfirstShort : ∀ parameter,
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I)
          (family.firstFamily cut parameter) time‖) <
        Real.pi / 2)
    (hsecondShort : ∀ parameter,
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I)
          (family.secondFamily cut parameter) time‖) <
        Real.pi / 2)
    (firstInitial :
      LongHomotopy.SmoothShortExpMapPathLift
        (I := I) (M := M) base 0 1
          (family.firstFamily cut 0))
    (secondInitial :
      LongHomotopy.SmoothShortExpMapPathLift
        (I := I) (M := M) base 0 1
          (family.secondFamily cut 0))
    (hstart : firstInitial.lift 1 ≠ secondInitial.lift 1)
    (hterminal : (family.path 1).toFun = fun _ => base) :
    False := by
  apply LongHomotopy.smoothShortPathFamilies_obstruct_of_initialLifts
    (I := I) (M := M) cov htor hmet hpinch base
      (family.firstFamily cut) (family.secondFamily cut)
      (family.continuous_firstFamily cut hcut)
      (family.continuous_secondFamily cut hcut)
      (family.firstFamily_zero cut) (family.secondFamily_zero cut)
      (family.firstFamily_contMDiff_one cut)
      (family.secondFamily_contMDiff_one cut)
      (family.firstFamily_intervalIntegrable cut)
      (family.secondFamily_intervalIntegrable cut)
      hfirstShort hsecondShort
      (family.families_endpoint_eq cut)
      firstInitial secondInitial hstart
  · funext time
    change family.path 1 (cut 1 * flatStep time) = base
    exact congrFun hterminal _
  · funext time
    change family.path 1
        (1 - (1 - cut 1) * flatStep time) = base
    exact congrFun hterminal _

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem BalancedCut.obstruct
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) (base : M)
    {family : BasedFlatPathFamily (I := I) base}
    (balanced : BalancedCut (I := I) family)
    (firstInitial :
      LongHomotopy.SmoothShortExpMapPathLift
        (I := I) (M := M) base 0 1
          (family.firstFamily balanced.cut 0))
    (secondInitial :
      LongHomotopy.SmoothShortExpMapPathLift
        (I := I) (M := M) base 0 1
          (family.secondFamily balanced.cut 0))
    (hstart : firstInitial.lift 1 ≠ secondInitial.lift 1)
    (hterminal : (family.path 1).toFun = fun _ => base) :
    False :=
  BasedFlatPathFamily.obstruct
    (I := I) (M := M) cov htor hmet hpinch base
      family balanced.cut balanced.continuous_cut
      balanced.first_speed_lt balanced.second_speed_lt
      firstInitial secondInitial hstart hterminal

end BasedFlatPathFamily

omit [CompleteSpace E] [Nonempty M] in
theorem shortEdgeFlatPath_pathELength (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(ShortEndpointPair.set (M := M) radius)) :
    Manifold.pathELength I
        (shortEdgeFlatPath (I := I) radius hradius hglobal endpoints) 0 1 =
      ENNReal.ofReal (dist endpoints.1.1 endpoints.1.2) := by
  let state :=
    ShortEndpointPair.tangentState
      (I := I) radius hradius hglobal endpoints
  have hpath :
      (shortEdgeFlatPath
        (I := I) radius hradius hglobal endpoints).toFun =
        (geodesic (I := I) (M := M) state.1 state.2) ∘ flatStep := by
    funext time
    change expMap (I := I) (M := M) state.1
        (flatStep time • state.2) =
      geodesic (I := I) (M := M) state.1 state.2 (flatStep time)
    rw [expMap_smul]
  rw [hpath]
  have hreparam :=
    Manifold.pathELength_comp_of_monotoneOn
      (I := I)
      (γ := geodesic (I := I) (M := M) state.1 state.2)
      (f := flatStep) (a := 0) (b := 1) (by norm_num)
      (flatStep_monotone.monotoneOn (Icc (0 : ℝ) 1))
      ((flatStep_contDiff.differentiable
        (by norm_num)).differentiableOn)
      ((geodesic_contMDiff_two
        (I := I) (M := M) state.1 state.2).mdifferentiable
          (by norm_num)).mdifferentiableOn
  rw [flatStep_zero, flatStep_one] at hreparam
  rw [hreparam,
    FillingSampling.geodesic_pathELength_zero_eq_mul_norm
      (I := I) state.1 state.2 (by norm_num),
    ShortEndpointPair.tangentState_norm
      (I := I) radius hradius hglobal endpoints]
  congr 2
  ring

omit [CompleteSpace E] [Nonempty M] in
theorem shortEdgePath_eq_const_of_dist_eq_zero
    (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (endpoints : ↥(ShortEndpointPair.set (M := M) radius))
    (hdistance : dist endpoints.1.1 endpoints.1.2 = 0) :
    shortEdgePath (I := I) radius hradius hglobal endpoints =
      fun _ => endpoints.1.1 := by
  let state :=
    ShortEndpointPair.tangentState
      (I := I) radius hradius hglobal endpoints
  have hnorm : ‖state.2‖ = 0 := by
    rw [ShortEndpointPair.tangentState_norm
      (I := I) radius hradius hglobal endpoints]
    exact hdistance
  have hzero : state.2 = 0 :=
    norm_eq_zero.mp hnorm
  funext time
  change expMap (I := I) (M := M) state.1
      (flatStep time • state.2) = endpoints.1.1
  rw [hzero, smul_zero, expMap_zero,
    ShortEndpointPair.tangentState_base
      (I := I) radius hradius hglobal endpoints]

inductive ShortChain (radius : ℝ) : M → M → Type uM
  | edge {source target : M}
      (short : dist target source ≤ radius) :
      ShortChain radius source target
  | cons {source middle target : M}
      (short : dist middle source ≤ radius)
      (tail : ShortChain radius middle target) :
      ShortChain radius source target

namespace ShortChain

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def length {radius : ℝ} {source target : M}
    (chain : ShortChain (M := M) radius source target) : ℝ :=
  match chain with
  | .edge (source := source) (target := target) _ =>
      dist source target
  | .cons (source := source) (middle := middle) short tail =>
      dist source middle + length tail

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem length_nonneg {radius : ℝ} {source target : M}
    (chain : ShortChain (M := M) radius source target) :
    0 ≤ chain.length := by
  induction chain with
  | edge =>
      exact dist_nonneg
  | cons _ tail inductionHypothesis =>
      exact add_nonneg dist_nonneg inductionHypothesis

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def edgeCount {radius : ℝ} {source target : M}
    (chain : ShortChain (M := M) radius source target) : ℕ :=
  match chain with
  | .edge _ => 1
  | .cons _ tail => tail.edgeCount + 1

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def augmentedLength {radius : ℝ} {source target : M}
    (chain : ShortChain (M := M) radius source target)
    (padding : ℝ) : ℝ :=
  chain.length + chain.edgeCount * padding

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem edgeCount_pos {radius : ℝ} {source target : M}
    (chain : ShortChain (M := M) radius source target) :
    0 < chain.edgeCount := by
  induction chain with
  | edge => norm_num [edgeCount]
  | cons _ tail inductionHypothesis =>
      simp only [edgeCount]
      omega

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem augmentedLength_pos {radius padding : ℝ}
    (hpadding : 0 < padding) {source target : M}
    (chain : ShortChain (M := M) radius source target) :
    0 < chain.augmentedLength padding := by
  unfold augmentedLength
  have hcount : 0 < (chain.edgeCount : ℝ) := by
    exact_mod_cast chain.edgeCount_pos
  exact add_pos_of_nonneg_of_pos chain.length_nonneg
    (mul_pos hcount hpadding)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem length_le_augmentedLength {radius padding : ℝ}
    (hpadding : 0 ≤ padding) {source target : M}
    (chain : ShortChain (M := M) radius source target) :
    chain.length ≤ chain.augmentedLength padding := by
  unfold augmentedLength
  have hcount : 0 ≤ (chain.edgeCount : ℝ) := by positivity
  exact le_add_of_nonneg_right (mul_nonneg hcount hpadding)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem weightedCut_left_scalar_bound
    {edge radius padding tailLength tailWeight time : ℝ}
    (hedgeNonnegative : 0 ≤ edge) (hedgeRadius : edge ≤ radius)
    (hpadding : 0 < padding) (htailWeight : 0 < tailWeight)
    (htimeCut :
      time ≤ (edge + padding) / (edge + padding + tailWeight))
    (htailLength : tailLength ≤ tailWeight) :
    edge + tailLength ≤
      (1 - time) * (edge + padding + tailWeight) + radius := by
  have htotalWeight : 0 < edge + padding + tailWeight := by
    linarith
  have htimeWeight :
      time * (edge + padding + tailWeight) ≤ edge + padding :=
    (le_div_iff₀ htotalWeight).mp htimeCut
  linarith

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem weightedCut_right_scalar_identities
    {edge padding tailWeight time : ℝ}
    (hedgeNonnegative : 0 ≤ edge) (hpadding : 0 < padding)
    (htailWeight : 0 < tailWeight) :
    let totalWeight := edge + padding + tailWeight
    let cut := (edge + padding) / totalWeight
    let tailTime := (time - cut) / (1 - cut)
    tailTime * tailWeight =
        time * totalWeight - (edge + padding) ∧
      (1 - tailTime) * tailWeight =
        (1 - time) * totalWeight := by
  dsimp only
  have htotalWeight : edge + padding + tailWeight ≠ 0 := by
    linarith
  have htailWeightNe : tailWeight ≠ 0 :=
    ne_of_gt htailWeight
  have hdenominator :
      1 - (edge + padding) / (edge + padding + tailWeight) =
        tailWeight / (edge + padding + tailWeight) := by
    field_simp
    ring
  rw [hdenominator]
  constructor
  · field_simp
  · field_simp
    ring

omit [CompleteSpace E] [Nonempty M] in
noncomputable def toFlatPath {radius : ℝ}
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    {source target : M}
    (chain : ShortChain (M := M) radius source target) :
    FlatPath (I := I) source target :=
  match chain with
  | .edge (source := source) (target := target) short =>
      shortEdgeFlatPath (I := I) radius hradius hglobal
        ⟨(source, target), short⟩
  | .cons (source := source) (middle := middle) short tail =>
      (shortEdgeFlatPath (I := I) radius hradius hglobal
        ⟨(source, middle), short⟩).join
          (toFlatPath hradius hglobal tail)

omit [CompleteSpace E] [Nonempty M] in
noncomputable def toWeightedFlatPath {radius padding : ℝ}
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hpadding : 0 < padding)
    {source target : M}
    (chain : ShortChain (M := M) radius source target) :
    FlatPath (I := I) source target :=
  match chain with
  | .edge (source := source) (target := target) short =>
      shortEdgeFlatPath (I := I) radius hradius hglobal
        ⟨(source, target), short⟩
  | .cons (source := source) (middle := middle) short tail =>
      let first :=
        shortEdgeFlatPath (I := I) radius hradius hglobal
          ⟨(source, middle), short⟩
      let firstWeight := dist source middle + padding
      let totalWeight := firstWeight + tail.augmentedLength padding
      have hfirstWeight : 0 < firstWeight :=
        add_pos_of_nonneg_of_pos dist_nonneg hpadding
      have htailWeight : 0 < tail.augmentedLength padding :=
        tail.augmentedLength_pos hpadding
      have htotalWeight : 0 < totalWeight :=
        add_pos hfirstWeight htailWeight
      have hcutPositive : 0 < firstWeight / totalWeight :=
        div_pos hfirstWeight htotalWeight
      have hcutOne : firstWeight / totalWeight < 1 := by
        rw [div_lt_one htotalWeight]
        exact lt_add_of_pos_right firstWeight htailWeight
      first.joinAt
        (toWeightedFlatPath hradius hglobal hpadding tail)
        (firstWeight / totalWeight) hcutPositive hcutOne

omit [CompleteSpace E] [Nonempty M] in
theorem pathELength_toFlatPath {radius : ℝ}
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    {source target : M}
    (chain : ShortChain (M := M) radius source target) :
    Manifold.pathELength I (chain.toFlatPath hradius hglobal) 0 1 =
      ENNReal.ofReal chain.length := by
  induction chain with
  | edge short =>
      change Manifold.pathELength I
          (shortEdgeFlatPath
            (I := I) radius hradius hglobal ⟨(_, _), short⟩) 0 1 =
        ENNReal.ofReal (Dist.dist _ _)
      exact shortEdgeFlatPath_pathELength
        (I := I) radius hradius hglobal ⟨(_, _), short⟩
  | cons short tail inductionHypothesis =>
      change Manifold.pathELength I
          ((shortEdgeFlatPath
            (I := I) radius hradius hglobal ⟨(_, _), short⟩).join
              (toFlatPath hradius hglobal tail)) 0 1 =
        ENNReal.ofReal (Dist.dist _ _ + tail.length)
      rw [FlatPath.pathELength_join,
        shortEdgeFlatPath_pathELength
          (I := I) radius hradius hglobal ⟨(_, _), short⟩,
        inductionHypothesis]
      rw [← ENNReal.ofReal_add
        (dist_nonneg : 0 ≤ Dist.dist _ _)]
      exact tail.length_nonneg

omit [CompleteSpace E] [Nonempty M] in
theorem pathELength_toWeightedFlatPath {radius padding : ℝ}
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hpadding : 0 < padding)
    {source target : M}
    (chain : ShortChain (M := M) radius source target) :
    Manifold.pathELength I
        (chain.toWeightedFlatPath hradius hglobal hpadding) 0 1 =
      ENNReal.ofReal chain.length := by
  induction chain with
  | @edge source target short =>
      change Manifold.pathELength I
          (shortEdgeFlatPath
            (I := I) radius hradius hglobal
              ⟨(source, target), short⟩) 0 1 =
        ENNReal.ofReal (Dist.dist source target)
      exact shortEdgeFlatPath_pathELength
        (I := I) radius hradius hglobal
          ⟨(source, target), short⟩
  | @cons source middle target short tail inductionHypothesis =>
      let first :=
        shortEdgeFlatPath (I := I) radius hradius hglobal
          ⟨(source, middle), short⟩
      let firstWeight := Dist.dist source middle + padding
      let totalWeight := firstWeight + tail.augmentedLength padding
      have hfirstWeight : 0 < firstWeight :=
        add_pos_of_nonneg_of_pos dist_nonneg hpadding
      have htailWeight : 0 < tail.augmentedLength padding :=
        tail.augmentedLength_pos hpadding
      have htotalWeight : 0 < totalWeight :=
        add_pos hfirstWeight htailWeight
      have hcutPositive : 0 < firstWeight / totalWeight :=
        div_pos hfirstWeight htotalWeight
      have hcutOne : firstWeight / totalWeight < 1 := by
        rw [div_lt_one htotalWeight]
        exact lt_add_of_pos_right firstWeight htailWeight
      change Manifold.pathELength I
          (first.joinAt
            (tail.toWeightedFlatPath hradius hglobal hpadding)
            (firstWeight / totalWeight) hcutPositive hcutOne) 0 1 =
        ENNReal.ofReal (Dist.dist source middle + tail.length)
      rw [first.pathELength_joinAt
        (tail.toWeightedFlatPath hradius hglobal hpadding)
        (firstWeight / totalWeight) hcutPositive hcutOne,
        shortEdgeFlatPath_pathELength
          (I := I) radius hradius hglobal ⟨(source, middle), short⟩,
        inductionHypothesis]
      rw [← ENNReal.ofReal_add
        (dist_nonneg : 0 ≤ Dist.dist source middle)]
      exact tail.length_nonneg

omit [CompleteSpace E] [Nonempty M] in
theorem toWeightedFlatPath_eq_const_of_length_eq_zero
    {radius padding : ℝ}
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hpadding : 0 < padding)
    {source target : M}
    (chain : ShortChain (M := M) radius source target)
    (hlength : chain.length = 0) :
    (chain.toWeightedFlatPath hradius hglobal hpadding).toFun =
      fun _ => source := by
  induction chain with
  | @edge source target short =>
      change Dist.dist source target = 0 at hlength
      change
        shortEdgePath (I := I) radius hradius hglobal
          ⟨(source, target), short⟩ = fun _ => source
      exact shortEdgePath_eq_const_of_dist_eq_zero
        (I := I) radius hradius hglobal
          ⟨(source, target), short⟩ hlength
  | @cons source middle target short tail inductionHypothesis =>
      change Dist.dist source middle + tail.length = 0 at hlength
      have hedge : Dist.dist source middle = 0 := by
        linarith [show 0 ≤ Dist.dist source middle from dist_nonneg,
          tail.length_nonneg]
      have htail : tail.length = 0 := by
        linarith [show 0 ≤ Dist.dist source middle from dist_nonneg,
          tail.length_nonneg]
      have hsourceMiddle : source = middle :=
        dist_eq_zero.mp hedge
      let first :=
        shortEdgeFlatPath (I := I) radius hradius hglobal
          ⟨(source, middle), short⟩
      let firstWeight := Dist.dist source middle + padding
      let totalWeight :=
        firstWeight + tail.augmentedLength padding
      have hfirstWeight : 0 < firstWeight :=
        add_pos_of_nonneg_of_pos dist_nonneg hpadding
      have htailWeight : 0 < tail.augmentedLength padding :=
        tail.augmentedLength_pos hpadding
      have htotalWeight : 0 < totalWeight :=
        add_pos hfirstWeight htailWeight
      have hcutPositive : 0 < firstWeight / totalWeight :=
        div_pos hfirstWeight htotalWeight
      have hcutOne : firstWeight / totalWeight < 1 := by
        rw [div_lt_one htotalWeight]
        exact lt_add_of_pos_right firstWeight htailWeight
      have hfirst :
          first.toFun = fun _ => source := by
        exact shortEdgePath_eq_const_of_dist_eq_zero
          (I := I) radius hradius hglobal
            ⟨(source, middle), short⟩ hedge
      have htailPath :
          (tail.toWeightedFlatPath
            hradius hglobal hpadding).toFun = fun _ => middle :=
        inductionHypothesis htail
      change
        (first.joinAt
          (tail.toWeightedFlatPath hradius hglobal hpadding)
          (firstWeight / totalWeight) hcutPositive hcutOne).toFun =
            fun _ => source
      funext time
      by_cases htime : time ≤ firstWeight / totalWeight
      · rw [first.joinAt_apply_of_le
          (tail.toWeightedFlatPath hradius hglobal hpadding)
          (firstWeight / totalWeight) hcutPositive hcutOne htime,
          congrFun hfirst]
      · have htimeStrict : firstWeight / totalWeight < time :=
          lt_of_not_ge htime
        rw [first.joinAt_apply_of_lt
          (tail.toWeightedFlatPath hradius hglobal hpadding)
          (firstWeight / totalWeight) hcutPositive hcutOne htimeStrict,
          congrFun htailPath, ← hsourceMiddle]

omit [CompleteSpace E] [Nonempty M] in
theorem pathELength_toWeightedFlatPath_bounds {radius padding : ℝ}
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hpadding : 0 < padding)
    {source target : M}
    (chain : ShortChain (M := M) radius source target)
    (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) :
    Manifold.pathELength I
        (chain.toWeightedFlatPath hradius hglobal hpadding) 0 time ≤
      ENNReal.ofReal
        (time * chain.augmentedLength padding + radius) ∧
    Manifold.pathELength I
        (chain.toWeightedFlatPath hradius hglobal hpadding) time 1 ≤
      ENNReal.ofReal
        ((1 - time) * chain.augmentedLength padding + radius) := by
  induction chain generalizing time with
  | @edge source target short =>
      let edgePath :=
        shortEdgeFlatPath (I := I) radius hradius hglobal
          ⟨(source, target), short⟩
      have hedgeRadius : Dist.dist source target ≤ radius := by
        simpa only [dist_comm] using short
      have hfull :
          Manifold.pathELength I edgePath 0 1 =
            ENNReal.ofReal (Dist.dist source target) :=
        shortEdgeFlatPath_pathELength
          (I := I) radius hradius hglobal
            ⟨(source, target), short⟩
      have hprefix :
          Manifold.pathELength I edgePath 0 time ≤
            Manifold.pathELength I edgePath 0 1 :=
        Manifold.pathELength_mono le_rfl htime.2
      have hsuffix :
          Manifold.pathELength I edgePath time 1 ≤
            Manifold.pathELength I edgePath 0 1 :=
        Manifold.pathELength_mono htime.1 le_rfl
      have hweighted :
          (ShortChain.edge short).toWeightedFlatPath
              hradius hglobal hpadding =
            edgePath := rfl
      have haugmented :
          (ShortChain.edge short).augmentedLength padding =
            Dist.dist source target + padding := by
        simp only [augmentedLength, length, edgeCount]
        ring
      rw [hweighted, haugmented]
      constructor
      · rw [hfull] at hprefix
        exact hprefix.trans (ENNReal.ofReal_le_ofReal (by
          have hproduct : 0 ≤
              time * (Dist.dist source target + padding) := by
            exact mul_nonneg htime.1
              (add_nonneg dist_nonneg hpadding.le)
          linarith))
      · rw [hfull] at hsuffix
        exact hsuffix.trans (ENNReal.ofReal_le_ofReal (by
          have hproduct : 0 ≤
              (1 - time) * (Dist.dist source target + padding) := by
            exact mul_nonneg (sub_nonneg.mpr htime.2)
              (add_nonneg dist_nonneg hpadding.le)
          linarith))
  | @cons source middle target short tail inductionHypothesis =>
      let edgeLength := Dist.dist source middle
      let first :=
        shortEdgeFlatPath (I := I) radius hradius hglobal
          ⟨(source, middle), short⟩
      let firstWeight := edgeLength + padding
      let tailWeight := tail.augmentedLength padding
      let totalWeight := firstWeight + tailWeight
      let cut := firstWeight / totalWeight
      have hedgeRadius : edgeLength ≤ radius := by
        dsimp only [edgeLength]
        simpa only [dist_comm] using short
      have hfirstWeight : 0 < firstWeight :=
        add_pos_of_nonneg_of_pos dist_nonneg hpadding
      have htailWeight : 0 < tailWeight :=
        tail.augmentedLength_pos hpadding
      have htotalWeight : 0 < totalWeight :=
        add_pos hfirstWeight htailWeight
      have hcutPositive : 0 < cut :=
        div_pos hfirstWeight htotalWeight
      have hcutOne : cut < 1 := by
        dsimp only [cut]
        rw [div_lt_one htotalWeight]
        exact lt_add_of_pos_right firstWeight htailWeight
      have haugmented :
          (ShortChain.cons short tail).augmentedLength padding =
            totalWeight := by
        dsimp only [ShortChain.augmentedLength, ShortChain.length,
          ShortChain.edgeCount, totalWeight, firstWeight,
          tailWeight, edgeLength]
        push_cast
        ring
      rw [haugmented]
      change
        Manifold.pathELength I
            (first.joinAt
              (tail.toWeightedFlatPath hradius hglobal hpadding)
              cut hcutPositive hcutOne) 0 time ≤
          ENNReal.ofReal (time * totalWeight + radius) ∧
        Manifold.pathELength I
            (first.joinAt
              (tail.toWeightedFlatPath hradius hglobal hpadding)
              cut hcutPositive hcutOne) time 1 ≤
          ENNReal.ofReal ((1 - time) * totalWeight + radius)
      have hfirstLength :
          Manifold.pathELength I first 0 1 =
            ENNReal.ofReal edgeLength := by
        exact shortEdgeFlatPath_pathELength
          (I := I) radius hradius hglobal
            ⟨(source, middle), short⟩
      have hleftLength :
          Manifold.pathELength I
              (first.joinAt
                (tail.toWeightedFlatPath hradius hglobal hpadding)
                cut hcutPositive hcutOne) 0 cut =
            Manifold.pathELength I first 0 1 :=
        first.pathELength_joinAt_left
          (tail.toWeightedFlatPath hradius hglobal hpadding)
          cut hcutPositive hcutOne
      have hrightLength :
          Manifold.pathELength I
              (first.joinAt
                (tail.toWeightedFlatPath hradius hglobal hpadding)
                cut hcutPositive hcutOne) cut 1 =
            Manifold.pathELength I
              (tail.toWeightedFlatPath hradius hglobal hpadding) 0 1 :=
        first.pathELength_joinAt_right
          (tail.toWeightedFlatPath hradius hglobal hpadding)
          cut hcutPositive hcutOne
      have htailLength :
          Manifold.pathELength I
              (tail.toWeightedFlatPath hradius hglobal hpadding) 0 1 =
            ENNReal.ofReal tail.length :=
        tail.pathELength_toWeightedFlatPath
          hradius hglobal hpadding
      by_cases htimeCut : time ≤ cut
      · constructor
        · calc
            Manifold.pathELength I
                (first.joinAt
                  (tail.toWeightedFlatPath hradius hglobal hpadding)
                  cut hcutPositive hcutOne) 0 time ≤
                Manifold.pathELength I
                  (first.joinAt
                    (tail.toWeightedFlatPath hradius hglobal hpadding)
                    cut hcutPositive hcutOne) 0 cut :=
              Manifold.pathELength_mono le_rfl htimeCut
            _ = ENNReal.ofReal edgeLength := by
              rw [hleftLength, hfirstLength]
            _ ≤ ENNReal.ofReal (time * totalWeight + radius) :=
              ENNReal.ofReal_le_ofReal (by
                have hproduct : 0 ≤ time * totalWeight :=
                  mul_nonneg htime.1 htotalWeight.le
                linarith)
        · have hadd := Manifold.pathELength_add
              (I := I)
              (γ := first.joinAt
                (tail.toWeightedFlatPath hradius hglobal hpadding)
                cut hcutPositive hcutOne)
              htimeCut hcutOne.le
          rw [← hadd]
          calc
            Manifold.pathELength I
                  (first.joinAt
                    (tail.toWeightedFlatPath hradius hglobal hpadding)
                    cut hcutPositive hcutOne) time cut +
                Manifold.pathELength I
                  (first.joinAt
                    (tail.toWeightedFlatPath hradius hglobal hpadding)
                    cut hcutPositive hcutOne) cut 1 ≤
                Manifold.pathELength I
                    (first.joinAt
                      (tail.toWeightedFlatPath hradius hglobal hpadding)
                      cut hcutPositive hcutOne) 0 cut +
                  Manifold.pathELength I
                    (first.joinAt
                      (tail.toWeightedFlatPath hradius hglobal hpadding)
                      cut hcutPositive hcutOne) cut 1 :=
              add_le_add
                (Manifold.pathELength_mono htime.1 le_rfl) le_rfl
            _ = ENNReal.ofReal edgeLength +
                ENNReal.ofReal tail.length := by
              rw [hleftLength, hfirstLength, hrightLength, htailLength]
            _ = ENNReal.ofReal (edgeLength + tail.length) := by
              rw [ENNReal.ofReal_add dist_nonneg tail.length_nonneg]
            _ ≤ ENNReal.ofReal
                ((1 - time) * totalWeight + radius) :=
              ENNReal.ofReal_le_ofReal (by
                exact weightedCut_left_scalar_bound
                  dist_nonneg hedgeRadius hpadding htailWeight
                  (by simpa only [cut, totalWeight, firstWeight,
                    tailWeight, edgeLength] using htimeCut)
                  (tail.length_le_augmentedLength hpadding.le))
      · have hcutTime : cut ≤ time := le_of_lt (lt_of_not_ge htimeCut)
        let tailTime := (time - cut) / (1 - cut)
        have honeCutPositive : 0 < 1 - cut := sub_pos.mpr hcutOne
        have htailTimeNonnegative : 0 ≤ tailTime := by
          dsimp only [tailTime]
          exact div_nonneg (sub_nonneg.mpr hcutTime)
            honeCutPositive.le
        have htailTimeOne : tailTime ≤ 1 := by
          dsimp only [tailTime]
          rw [div_le_one honeCutPositive]
          linarith [htime.2]
        have htailTime : tailTime ∈ Icc (0 : ℝ) 1 :=
          ⟨htailTimeNonnegative, htailTimeOne⟩
        obtain ⟨htailPrefix, htailSuffix⟩ :=
          inductionHypothesis tailTime htailTime
        have hrightPrefix :
            Manifold.pathELength I
                (first.joinAt
                  (tail.toWeightedFlatPath hradius hglobal hpadding)
                  cut hcutPositive hcutOne) cut time =
              Manifold.pathELength I
                (tail.toWeightedFlatPath hradius hglobal hpadding)
                0 tailTime := by
          exact first.pathELength_joinAt_right_prefix
            (tail.toWeightedFlatPath hradius hglobal hpadding)
            cut hcutPositive hcutOne hcutTime htime.2
        have hrightSuffix :
            Manifold.pathELength I
                (first.joinAt
                  (tail.toWeightedFlatPath hradius hglobal hpadding)
                  cut hcutPositive hcutOne) time 1 =
              Manifold.pathELength I
                (tail.toWeightedFlatPath hradius hglobal hpadding)
                tailTime 1 := by
          exact first.pathELength_joinAt_right_suffix
            (tail.toWeightedFlatPath hradius hglobal hpadding)
            cut hcutPositive hcutOne hcutTime htime.2
        have hscalar :=
          weightedCut_right_scalar_identities
            (edge := edgeLength) (padding := padding)
            (tailWeight := tailWeight) (time := time)
            dist_nonneg hpadding htailWeight
        have hprefixScalar :
            edgeLength + (tailTime * tailWeight + radius) ≤
              time * totalWeight + radius := by
          have hidentity : tailTime * tailWeight =
              time * totalWeight - firstWeight := by
            simpa only [tailTime, cut, totalWeight, firstWeight,
              tailWeight, edgeLength] using hscalar.1
          dsimp only [firstWeight] at hidentity
          linarith
        have hsuffixScalar :
            (1 - tailTime) * tailWeight + radius =
              (1 - time) * totalWeight + radius := by
          have hidentity : (1 - tailTime) * tailWeight =
              (1 - time) * totalWeight := by
            simpa only [tailTime, cut, totalWeight, firstWeight,
              tailWeight, edgeLength] using hscalar.2
          rw [hidentity]
        constructor
        · have hadd := Manifold.pathELength_add
              (I := I)
              (γ := first.joinAt
                (tail.toWeightedFlatPath hradius hglobal hpadding)
                cut hcutPositive hcutOne)
              hcutPositive.le hcutTime
          rw [← hadd]
          calc
            Manifold.pathELength I
                  (first.joinAt
                    (tail.toWeightedFlatPath hradius hglobal hpadding)
                    cut hcutPositive hcutOne) 0 cut +
                Manifold.pathELength I
                  (first.joinAt
                    (tail.toWeightedFlatPath hradius hglobal hpadding)
                    cut hcutPositive hcutOne) cut time =
                ENNReal.ofReal edgeLength +
                  Manifold.pathELength I
                    (tail.toWeightedFlatPath hradius hglobal hpadding)
                    0 tailTime := by
              rw [hleftLength, hfirstLength, hrightPrefix]
            _ ≤ ENNReal.ofReal edgeLength +
                ENNReal.ofReal
                  (tailTime * tailWeight + radius) :=
              add_le_add le_rfl htailPrefix
            _ = ENNReal.ofReal
                (edgeLength + (tailTime * tailWeight + radius)) := by
              rw [ENNReal.ofReal_add dist_nonneg]
              exact add_nonneg
                (mul_nonneg htailTimeNonnegative htailWeight.le)
                hradius.le
            _ ≤ ENNReal.ofReal (time * totalWeight + radius) :=
              ENNReal.ofReal_le_ofReal hprefixScalar
        · rw [hrightSuffix]
          exact htailSuffix.trans
            (ENNReal.ofReal_le_ofReal hsuffixScalar.le)

omit [CompleteSpace E] [Nonempty M] in
theorem pathELength_toWeightedFlatPath_half_lt {radius padding : ℝ}
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hpadding : 0 < padding)
    {source target : M}
    (chain : ShortChain (M := M) radius source target)
    (hshort :
      chain.augmentedLength padding / 2 + radius < Real.pi / 2) :
    Manifold.pathELength I
        (chain.toWeightedFlatPath hradius hglobal hpadding) 0 (1 / 2) <
      ENNReal.ofReal (Real.pi / 2) ∧
    Manifold.pathELength I
        (chain.toWeightedFlatPath hradius hglobal hpadding) (1 / 2) 1 <
      ENNReal.ofReal (Real.pi / 2) := by
  obtain ⟨hprefix, hsuffix⟩ :=
    chain.pathELength_toWeightedFlatPath_bounds
      hradius hglobal hpadding (1 / 2) (by constructor <;> norm_num)
  have hclock :
      (1 / 2 : ℝ) * chain.augmentedLength padding + radius =
        chain.augmentedLength padding / 2 + radius := by ring
  have hreverseClock :
      (1 - (1 / 2 : ℝ)) * chain.augmentedLength padding + radius =
        chain.augmentedLength padding / 2 + radius := by ring
  rw [hclock] at hprefix
  constructor
  · exact hprefix.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hshort)
  · rw [hreverseClock] at hsuffix
    exact hsuffix.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hshort)

structure WeightedShortChainFamily
    (base : M) (radius padding : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hpadding : 0 < padding) where
  chain : unitInterval → ShortChain (M := M) radius base base
  continuous_eval : Continuous (fun parameter : unitInterval × ℝ =>
    (chain parameter.1).toWeightedFlatPath
      hradius hglobal hpadding parameter.2)
  half_short : ∀ parameter,
    (chain parameter).augmentedLength padding / 2 + radius <
      Real.pi / 2

namespace WeightedShortChainFamily

omit [CompleteSpace E] [Nonempty M] in
noncomputable def toBasedFlatPathFamily
    {base : M} {radius padding : ℝ}
    {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {hpadding : 0 < padding}
    (family : WeightedShortChainFamily
      (I := I) base radius padding hradius hglobal hpadding) :
    BasedFlatPathFamily (I := I) base where
  path := fun parameter =>
    (family.chain parameter).toWeightedFlatPath
      hradius hglobal hpadding
  continuous_eval := family.continuous_eval

omit [CompleteSpace E] [Nonempty M] in
noncomputable def balancedCut
    {base : M} {radius padding : ℝ}
    {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {hpadding : 0 < padding}
    (family : WeightedShortChainFamily
      (I := I) base radius padding hradius hglobal hpadding) :
    BasedFlatPathFamily.BalancedCut
      (I := I) family.toBasedFlatPathFamily where
  cut := fun _ => 1 / 2
  continuous_cut := continuous_const
  cut_nonneg := fun _ => by norm_num
  cut_le_one := fun _ => by norm_num
  prefix_lt := fun parameter =>
    ((family.chain parameter).pathELength_toWeightedFlatPath_half_lt
      hradius hglobal hpadding (family.half_short parameter)).1
  suffix_lt := fun parameter =>
    ((family.chain parameter).pathELength_toWeightedFlatPath_half_lt
      hradius hglobal hpadding (family.half_short parameter)).2

end WeightedShortChainFamily

omit [CompleteSpace E] [Nonempty M] in
theorem speed_intervalIntegrable {radius : ℝ}
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    {source target : M}
    (chain : ShortChain (M := M) radius source target) :
    IntervalIntegrable
      (fun time =>
        ‖curveVelocity (I := I)
          (chain.toFlatPath hradius hglobal) time‖)
      MeasureTheory.volume 0 1 :=
  (chain.toFlatPath hradius hglobal).speed_intervalIntegrable

omit [CompleteSpace E] [Nonempty M] in
theorem speed_integral_eq_length {radius : ℝ}
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    {source target : M}
    (chain : ShortChain (M := M) radius source target) :
    (∫ time in (0 : ℝ)..1,
      ‖curveVelocity (I := I)
        (chain.toFlatPath hradius hglobal) time‖) =
      chain.length := by
  have hpathLength :=
    chain.pathELength_toFlatPath hradius hglobal
  rw [(chain.toFlatPath hradius hglobal).pathELength_eq_ofReal_speed_integral]
    at hpathLength
  apply (ENNReal.ofReal_eq_ofReal_iff
    (intervalIntegral.integral_nonneg (by norm_num)
      fun time _ => norm_nonneg _)
    chain.length_nonneg).mp
  exact hpathLength

omit [CompleteSpace E] [Nonempty M] in
theorem speed_integral_toWeightedFlatPath_eq_length
    {radius padding : ℝ}
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hpadding : 0 < padding)
    {source target : M}
    (chain : ShortChain (M := M) radius source target) :
    (∫ time in (0 : ℝ)..1,
      ‖curveVelocity (I := I)
        (chain.toWeightedFlatPath
          hradius hglobal hpadding) time‖) =
      chain.length := by
  have hpathLength :=
    chain.pathELength_toWeightedFlatPath
      hradius hglobal hpadding
  rw [(chain.toWeightedFlatPath
    hradius hglobal hpadding).pathELength_eq_ofReal_speed_integral]
      at hpathLength
  apply (ENNReal.ofReal_eq_ofReal_iff
    (intervalIntegral.integral_nonneg (by norm_num)
      fun time _ => norm_nonneg _)
    chain.length_nonneg).mp
  exact hpathLength

end ShortChain

inductive ContinuousShortChainFamily
    {P : Type uP} [TopologicalSpace P]
    (radius : ℝ) : (P → M) → (P → M) → Type (max uP uM)
  | edge {source target : P → M}
      (source_continuous : Continuous source)
      (target_continuous : Continuous target)
      (short : ∀ parameter, dist (target parameter) (source parameter) ≤ radius) :
      ContinuousShortChainFamily radius source target
  | cons {source middle target : P → M}
      (source_continuous : Continuous source)
      (middle_continuous : Continuous middle)
      (short : ∀ parameter, dist (middle parameter) (source parameter) ≤ radius)
      (tail : ContinuousShortChainFamily radius middle target) :
      ContinuousShortChainFamily radius source target

namespace ContinuousShortChainFamily

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def chain {P : Type uP} [TopologicalSpace P] {radius : ℝ}
    {source target : P → M}
    (family : ContinuousShortChainFamily
      (M := M) radius source target)
    (parameter : P) :
    ShortChain (M := M) radius (source parameter) (target parameter) :=
  match family with
  | .edge _ _ short => .edge (short parameter)
  | .cons _ _ short tail =>
      .cons (short parameter) (tail.chain parameter)

structure LengthData
    {P : Type uP} [TopologicalSpace P]
    (radius : ℝ) (source target : P → M) (value : P → ℝ) where
  family : ContinuousShortChainFamily (M := M) radius source target
  chain_length : ∀ parameter,
    (family.chain parameter).length = value parameter

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def LengthData.rebase
    {P : Type uP} [TopologicalSpace P]
    {radius : ℝ} {source target source' target' : P → M}
    {value : P → ℝ}
    (data : LengthData (M := M) radius source target value)
    (hsource : source = source') (htarget : target = target') :
    LengthData (M := M) radius source' target' value := by
  subst source'
  subst target'
  exact data

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem LengthData.rebase_chain_heq
    {P : Type uP} [TopologicalSpace P]
    {radius : ℝ} {source target source' target' : P → M}
    {value : P → ℝ}
    (data : LengthData (M := M) radius source target value)
    (hsource : source = source') (htarget : target = target')
    (parameter : P) :
    HEq ((data.rebase hsource htarget).family.chain parameter)
      (data.family.chain parameter) := by
  subst source'
  subst target'
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem continuous_length
    {P : Type uP} [TopologicalSpace P] {radius : ℝ}
    {source target : P → M}
    (family : ContinuousShortChainFamily
      (M := M) radius source target) :
    Continuous (fun parameter => (family.chain parameter).length) := by
  induction family with
  | edge source_continuous target_continuous short =>
      exact source_continuous.dist target_continuous
  | cons source_continuous middle_continuous short tail inductionHypothesis =>
      exact (source_continuous.dist middle_continuous).add
        inductionHypothesis

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def edgeCount
    {P : Type uP} [TopologicalSpace P] {radius : ℝ}
    {source target : P → M}
    (family : ContinuousShortChainFamily (M := M) radius source target) :
    ℕ :=
  match family with
  | .edge .. => 1
  | .cons _ _ _ tail => tail.edgeCount + 1

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem chain_edgeCount
    {P : Type uP} [TopologicalSpace P] {radius : ℝ}
    {source target : P → M}
    (family : ContinuousShortChainFamily
      (M := M) radius source target)
    (parameter : P) :
    (family.chain parameter).edgeCount = family.edgeCount := by
  induction family with
  | edge => rfl
  | cons _ _ _ tail inductionHypothesis =>
      simp only [chain, ShortChain.edgeCount, edgeCount]
      rw [inductionHypothesis]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem edgeCount_pos
    {P : Type uP} [TopologicalSpace P] {radius : ℝ}
    {source target : P → M}
    (family : ContinuousShortChainFamily
      (M := M) radius source target) :
    0 < family.edgeCount := by
  induction family with
  | edge => norm_num [edgeCount]
  | cons _ _ _ tail inductionHypothesis =>
      simp only [edgeCount]
      omega

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem continuous_augmentedLength
    {P : Type uP} [TopologicalSpace P] {radius padding : ℝ}
    {source target : P → M}
    (family : ContinuousShortChainFamily
      (M := M) radius source target) :
    Continuous (fun parameter =>
      (family.chain parameter).augmentedLength padding) := by
  have hconstant : Continuous (fun _ : P =>
      (family.edgeCount : ℝ) * padding) :=
    continuous_const
  apply (family.continuous_length.add hconstant).congr
  intro parameter
  unfold ShortChain.augmentedLength
  rw [family.chain_edgeCount parameter]
  rfl

omit [CompleteSpace E] [Nonempty M] in
theorem continuous_weightedEval
    {P : Type uP} [TopologicalSpace P] {radius padding : ℝ}
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hpadding : 0 < padding)
    {source target : P → M}
    (family : ContinuousShortChainFamily
      (M := M) radius source target) :
    Continuous (fun parameter : P × ℝ =>
      (family.chain parameter.1).toWeightedFlatPath
        hradius hglobal hpadding parameter.2) := by
  induction family with
  | @edge source target source_continuous target_continuous short =>
      let endpoints :
          P → ↥(ShortEndpointPair.set (M := M) radius) :=
        fun parameter =>
          ⟨(source parameter, target parameter), short parameter⟩
      have hendpoints : Continuous endpoints :=
        Continuous.subtype_mk
          (source_continuous.prodMk target_continuous) _
      have hcontinuous :=
        (continuous_shortEdgePath
          (I := I) radius hradius hglobal).comp
            ((hendpoints.comp continuous_fst).prodMk continuous_snd)
      change Continuous (fun parameter : P × ℝ =>
        shortEdgePath (I := I) radius hradius hglobal
          ⟨(source parameter.1, target parameter.1),
            short parameter.1⟩ parameter.2)
      apply hcontinuous.congr
      intro parameter
      rfl
  | @cons source middle target source_continuous middle_continuous
      short tail inductionHypothesis =>
      let firstFamily : P → ℝ → M := fun parameter =>
        shortEdgePath (I := I) radius hradius hglobal
          ⟨(source parameter, middle parameter), short parameter⟩
      let secondFamily : P → ℝ → M := fun parameter =>
        (tail.chain parameter).toWeightedFlatPath
          hradius hglobal hpadding
      let firstWeight : P → ℝ := fun parameter =>
        dist (source parameter) (middle parameter) + padding
      let tailWeight : P → ℝ := fun parameter =>
        (tail.chain parameter).augmentedLength padding
      let totalWeight : P → ℝ := fun parameter =>
        firstWeight parameter + tailWeight parameter
      let cut : P → ℝ := fun parameter =>
        firstWeight parameter / totalWeight parameter
      have hfirstWeight : ∀ parameter, 0 < firstWeight parameter :=
        fun parameter =>
          add_pos_of_nonneg_of_pos dist_nonneg hpadding
      have htailWeight : ∀ parameter, 0 < tailWeight parameter :=
        fun parameter =>
          (tail.chain parameter).augmentedLength_pos hpadding
      have htotalWeight : ∀ parameter, 0 < totalWeight parameter :=
        fun parameter =>
          add_pos (hfirstWeight parameter) (htailWeight parameter)
      have hcutPositive : ∀ parameter, 0 < cut parameter :=
        fun parameter =>
          div_pos (hfirstWeight parameter) (htotalWeight parameter)
      have hcutOne : ∀ parameter, cut parameter < 1 := by
        intro parameter
        dsimp only [cut]
        rw [div_lt_one (htotalWeight parameter)]
        exact lt_add_of_pos_right
          (firstWeight parameter) (htailWeight parameter)
      have hfirstFamily : Continuous (fun parameter : P × ℝ =>
          firstFamily parameter.1 parameter.2) := by
        let endpoints :
            P → ↥(ShortEndpointPair.set (M := M) radius) :=
          fun parameter =>
            ⟨(source parameter, middle parameter), short parameter⟩
        have hendpoints : Continuous endpoints :=
          Continuous.subtype_mk
            (source_continuous.prodMk middle_continuous) _
        exact (continuous_shortEdgePath
          (I := I) radius hradius hglobal).comp
            ((hendpoints.comp continuous_fst).prodMk continuous_snd)
      have hfirstWeightContinuous : Continuous firstWeight :=
        (source_continuous.dist middle_continuous).add continuous_const
      have htailWeightContinuous : Continuous tailWeight :=
        tail.continuous_augmentedLength
      have htotalWeightContinuous : Continuous totalWeight :=
        hfirstWeightContinuous.add htailWeightContinuous
      have hcutContinuous : Continuous cut :=
        hfirstWeightContinuous.div htotalWeightContinuous
          (fun parameter => ne_of_gt (htotalWeight parameter))
      have hmiddle : ∀ parameter,
          firstFamily parameter 1 = secondFamily parameter 0 := by
        intro parameter
        calc
          firstFamily parameter 1 = middle parameter := by
            exact shortEdgePath_one
              (I := I) radius hradius hglobal
                ⟨(source parameter, middle parameter), short parameter⟩
          _ = secondFamily parameter 0 := by
            exact ((tail.chain parameter).toWeightedFlatPath
              hradius hglobal hpadding).eventually_source.self_of_nhds.symm
      have hjoined :=
        continuous_joinAt_family
          (first := firstFamily) (second := secondFamily)
          hfirstFamily inductionHypothesis cut hcutContinuous
          hcutPositive hcutOne hmiddle
      apply hjoined.congr
      intro parameter
      by_cases hside : parameter.2 ≤ cut parameter.1
      · simp only [Set.piecewise, Set.mem_setOf_eq, hside, if_pos]
        change
          firstFamily parameter.1
              (parameter.2 / cut parameter.1) =
            (shortEdgeFlatPath (I := I) radius hradius hglobal
            ⟨(source parameter.1, middle parameter.1),
              short parameter.1⟩).joinAt
              ((tail.chain parameter.1).toWeightedFlatPath
                hradius hglobal hpadding)
              (cut parameter.1) (hcutPositive parameter.1)
              (hcutOne parameter.1) parameter.2
        exact ((shortEdgeFlatPath (I := I) radius hradius hglobal
          ⟨(source parameter.1, middle parameter.1),
            short parameter.1⟩).joinAt_apply_of_le
              ((tail.chain parameter.1).toWeightedFlatPath
                hradius hglobal hpadding)
              (cut parameter.1) (hcutPositive parameter.1)
              (hcutOne parameter.1) hside).symm
      · have hnotmem :
            parameter ∉ {current : P × ℝ |
              current.2 ≤ cut current.1} := by
          intro hmem
          exact hside hmem
        simp only [Set.piecewise, Set.mem_setOf_eq, hside, if_false]
        have hsideStrict : cut parameter.1 < parameter.2 :=
          lt_of_not_ge hside
        change
          secondFamily parameter.1
              ((parameter.2 - cut parameter.1) /
                (1 - cut parameter.1)) =
            (shortEdgeFlatPath (I := I) radius hradius hglobal
            ⟨(source parameter.1, middle parameter.1),
              short parameter.1⟩).joinAt
              ((tail.chain parameter.1).toWeightedFlatPath
              hradius hglobal hpadding)
              (cut parameter.1) (hcutPositive parameter.1)
              (hcutOne parameter.1) parameter.2
        exact ((shortEdgeFlatPath (I := I) radius hradius hglobal
          ⟨(source parameter.1, middle parameter.1),
            short parameter.1⟩).joinAt_apply_of_lt
              ((tail.chain parameter.1).toWeightedFlatPath
                hradius hglobal hpadding)
              (cut parameter.1) (hcutPositive parameter.1)
              (hcutOne parameter.1) hsideStrict).symm

omit [CompleteSpace E] [Nonempty M] in
noncomputable def toWeightedBasedFlatPathFamily
    {radius padding : ℝ}
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hpadding : 0 < padding)
    (base : M)
    (family : ContinuousShortChainFamily (M := M) radius
      (fun _ : unitInterval => base) (fun _ : unitInterval => base)) :
    BasedFlatPathFamily (I := I) base where
  path := fun parameter =>
    (family.chain parameter).toWeightedFlatPath
      hradius hglobal hpadding
  continuous_eval :=
    family.continuous_weightedEval hradius hglobal hpadding

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def alternating
    {P : Type uP} [TopologicalSpace P] (radius : ℝ) :
    ∀ count : ℕ,
      (even : P → Fin (count + 2) → M) →
      (odd : P → Fin (count + 1) → M) →
      (∀ index, Continuous (fun parameter => even parameter index)) →
      (∀ index, Continuous (fun parameter => odd parameter index)) →
      (∀ parameter index,
        dist (even parameter index.castSucc) (odd parameter index) ≤
            radius ∧
          dist (odd parameter index) (even parameter index.succ) ≤
            radius) →
      ContinuousShortChainFamily (M := M) radius
        (fun parameter => even parameter 0)
        (fun parameter => even parameter (Fin.last (count + 1)))
  | 0, even, odd, heven, hodd, hfine =>
      .cons (heven 0) (hodd 0)
        (fun parameter => by
          have hindex :
              (0 : Fin 1).castSucc = (0 : Fin 2) :=
            Fin.ext rfl
          calc
            dist (odd parameter 0) (even parameter 0) =
                dist (even parameter (0 : Fin 1).castSucc)
                  (odd parameter 0) := by
              rw [hindex, dist_comm]
            _ ≤ radius := (hfine parameter 0).1)
        (.edge (hodd 0) (heven (Fin.last 1))
          (fun parameter => by
            have hindex :
                (0 : Fin 1).succ = Fin.last 1 :=
              Fin.ext rfl
            calc
              dist (even parameter (Fin.last 1)) (odd parameter 0) =
                  dist (odd parameter 0)
                    (even parameter (0 : Fin 1).succ) := by
                rw [hindex, dist_comm]
              _ ≤ radius := (hfine parameter 0).2))
  | count + 1, even, odd, heven, hodd, hfine =>
      let shiftedEven : P → Fin (count + 2) → M :=
        fun parameter index => even parameter index.succ
      let shiftedOdd : P → Fin (count + 1) → M :=
        fun parameter index => odd parameter index.succ
      have hshiftedEven :
          ∀ index, Continuous
            (fun parameter => shiftedEven parameter index) :=
        fun index => heven index.succ
      have hshiftedOdd :
          ∀ index, Continuous
            (fun parameter => shiftedOdd parameter index) :=
        fun index => hodd index.succ
      have hshiftedFine :
          ∀ parameter index,
            dist (shiftedEven parameter index.castSucc)
                (shiftedOdd parameter index) ≤ radius ∧
              dist (shiftedOdd parameter index)
                (shiftedEven parameter index.succ) ≤ radius := by
        intro parameter index
        have hindex :
            index.castSucc.succ = index.succ.castSucc :=
          Fin.ext rfl
        rw [show shiftedEven parameter index.castSucc =
            even parameter index.castSucc.succ by rfl,
          show shiftedOdd parameter index =
            odd parameter index.succ by rfl,
          hindex,
          show shiftedEven parameter index.succ =
            even parameter index.succ.succ by rfl]
        exact hfine parameter index.succ
      .cons (heven 0) (hodd 0)
        (fun parameter => by
          have hindex :
              (0 : Fin (count + 2)).castSucc =
                (0 : Fin (count + 3)) :=
            Fin.ext rfl
          calc
            dist (odd parameter 0) (even parameter 0) =
                dist (even parameter
                  (0 : Fin (count + 2)).castSucc)
                  (odd parameter 0) := by
              rw [hindex, dist_comm]
            _ ≤ radius := (hfine parameter 0).1)
        (.cons (hodd 0) (heven 1)
          (fun parameter => by
            have hindex :
                (0 : Fin (count + 2)).succ =
                  (1 : Fin (count + 3)) :=
              Fin.ext rfl
            calc
              dist (even parameter 1) (odd parameter 0) =
                  dist (odd parameter 0)
                    (even parameter
                      (0 : Fin (count + 2)).succ) := by
                rw [hindex, dist_comm]
              _ ≤ radius := (hfine parameter 0).2)
          (alternating radius count shiftedEven shiftedOdd
            hshiftedEven hshiftedOdd hshiftedFine))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem alternating_chain_length
    {P : Type uP} [TopologicalSpace P] (radius : ℝ) :
    ∀ count : ℕ,
      (even : P → Fin (count + 2) → M) →
      (odd : P → Fin (count + 1) → M) →
      (heven : ∀ index,
        Continuous (fun parameter => even parameter index)) →
      (hodd : ∀ index,
        Continuous (fun parameter => odd parameter index)) →
      (hfine : ∀ parameter index,
        dist (even parameter index.castSucc) (odd parameter index) ≤
            radius ∧
          dist (odd parameter index) (even parameter index.succ) ≤
            radius) →
      ∀ parameter,
        ((alternating (M := M) radius count even odd
          heven hodd hfine).chain parameter).length =
          AlternatingBasedBrokenLoop.vertexDataLength
            (even parameter, odd parameter)
  | 0, even, odd, heven, hodd, hfine, parameter => by
      simp only [alternating, chain, ShortChain.length,
        AlternatingBasedBrokenLoop.vertexDataLength,
        Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      have hzero :
          (0 : Fin 1).castSucc = (0 : Fin 2) :=
        Fin.ext rfl
      have hone :
          Fin.last 1 = (0 : Fin 1).succ :=
        Fin.ext rfl
      rw [hzero, hone]
  | count + 1, even, odd, heven, hodd, hfine, parameter => by
      let shiftedEven : P → Fin (count + 2) → M :=
        fun current index => even current index.succ
      let shiftedOdd : P → Fin (count + 1) → M :=
        fun current index => odd current index.succ
      have hshiftedEven :
          ∀ index, Continuous
            (fun current => shiftedEven current index) :=
        fun index => heven index.succ
      have hshiftedOdd :
          ∀ index, Continuous
            (fun current => shiftedOdd current index) :=
        fun index => hodd index.succ
      have hshiftedFine :
          ∀ current index,
            dist (shiftedEven current index.castSucc)
                (shiftedOdd current index) ≤ radius ∧
              dist (shiftedOdd current index)
                (shiftedEven current index.succ) ≤ radius := by
        intro current index
        have hindex :
            index.castSucc.succ = index.succ.castSucc :=
          Fin.ext rfl
        rw [show shiftedEven current index.castSucc =
            even current index.castSucc.succ by rfl,
          show shiftedOdd current index =
            odd current index.succ by rfl,
          hindex,
          show shiftedEven current index.succ =
            even current index.succ.succ by rfl]
        exact hfine current index.succ
      have htail :=
        alternating_chain_length radius count shiftedEven shiftedOdd
          hshiftedEven hshiftedOdd hshiftedFine parameter
      change
        dist (even parameter 0) (odd parameter 0) +
            (dist (odd parameter 0) (even parameter 1) +
              ((alternating (M := M) radius count
                shiftedEven shiftedOdd hshiftedEven hshiftedOdd
                hshiftedFine).chain parameter).length) =
          ∑ index : Fin (count + 2),
            (dist (even parameter index.castSucc)
                (odd parameter index) +
              dist (odd parameter index)
                (even parameter index.succ))
      rw [Fin.sum_univ_succ, htail]
      change
        dist (even parameter 0) (odd parameter 0) +
            (dist (odd parameter 0) (even parameter 1) +
              ∑ index : Fin (count + 1),
                (dist (even parameter index.succ.castSucc)
                    (odd parameter index.succ) +
                  dist (odd parameter index.succ)
                    (even parameter index.succ.succ))) =
          (dist (even parameter 0) (odd parameter 0) +
            dist (odd parameter 0)
              (even parameter (0 : Fin (count + 2)).succ)) +
              ∑ index : Fin (count + 1),
                (dist (even parameter index.succ.castSucc)
                    (odd parameter index.succ) +
                  dist (odd parameter index.succ)
                    (even parameter index.succ.succ))
      have hone :
          (1 : Fin (count + 3)) =
            (0 : Fin (count + 2)).succ :=
        Fin.ext rfl
      rw [hone]
      ring

omit [CompleteSpace E] [Nonempty M] in
noncomputable def toWeightedFamily
    {radius padding : ℝ}
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hpadding : 0 < padding)
    (base : M)
    (family : ContinuousShortChainFamily (M := M) radius
      (fun _ : unitInterval => base) (fun _ : unitInterval => base))
    (hhalf : ∀ parameter,
      (family.chain parameter).augmentedLength padding / 2 + radius <
        Real.pi / 2) :
    ShortChain.WeightedShortChainFamily
      base radius padding hradius hglobal hpadding where
  chain := family.chain
  continuous_eval :=
    family.continuous_weightedEval hradius hglobal hpadding
  half_short := hhalf

end ContinuousShortChainFamily

namespace ShortChain

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def alternating (radius : ℝ) :
    ∀ count : ℕ,
      (even : Fin (count + 2) → M) →
      (odd : Fin (count + 1) → M) →
      (∀ index,
        dist (even index.castSucc) (odd index) ≤ radius ∧
          dist (odd index) (even index.succ) ≤ radius) →
      ShortChain (M := M) radius
        (even 0) (even (Fin.last (count + 1)))
  | 0, even, odd, hfine =>
      .cons (by
        have hindex :
            (0 : Fin 1).castSucc = (0 : Fin 2) :=
          Fin.ext rfl
        calc
          dist (odd 0) (even 0) =
              dist (even (0 : Fin 1).castSucc) (odd 0) := by
            rw [hindex, dist_comm]
          _ ≤ radius := (hfine 0).1)
        (.edge (by
          have hindex :
              (0 : Fin 1).succ = Fin.last 1 :=
            Fin.ext rfl
          calc
            dist (even (Fin.last 1)) (odd 0) =
                dist (odd 0) (even (0 : Fin 1).succ) := by
              rw [hindex, dist_comm]
            _ ≤ radius := (hfine 0).2))
  | count + 1, even, odd, hfine =>
      let shiftedEven : Fin (count + 2) → M :=
        fun index => even index.succ
      let shiftedOdd : Fin (count + 1) → M :=
        fun index => odd index.succ
      have hshiftedFine :
          ∀ index,
            dist (shiftedEven index.castSucc)
                (shiftedOdd index) ≤ radius ∧
              dist (shiftedOdd index)
                (shiftedEven index.succ) ≤ radius := by
        intro index
        have hindex :
            index.castSucc.succ = index.succ.castSucc :=
          Fin.ext rfl
        rw [show shiftedEven index.castSucc =
            even index.castSucc.succ by rfl,
          show shiftedOdd index = odd index.succ by rfl,
          hindex,
          show shiftedEven index.succ =
            even index.succ.succ by rfl]
        exact hfine index.succ
      .cons (by
        have hindex :
            (0 : Fin (count + 2)).castSucc =
              (0 : Fin (count + 3)) :=
          Fin.ext rfl
        calc
          dist (odd 0) (even 0) =
              dist (even (0 : Fin (count + 2)).castSucc)
                (odd 0) := by
            rw [hindex, dist_comm]
          _ ≤ radius := (hfine 0).1)
        (.cons (by
          have hindex :
              (0 : Fin (count + 2)).succ =
                (1 : Fin (count + 3)) :=
            Fin.ext rfl
          calc
            dist (even 1) (odd 0) =
                dist (odd 0)
                  (even (0 : Fin (count + 2)).succ) := by
              rw [hindex, dist_comm]
            _ ≤ radius := (hfine 0).2)
          (alternating radius count shiftedEven shiftedOdd hshiftedFine))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem alternating_proof_irrel
    (radius : ℝ) (count : ℕ)
    (even : Fin (count + 2) → M)
    (odd : Fin (count + 1) → M)
    (firstFine secondFine : ∀ index,
      dist (even index.castSucc) (odd index) ≤ radius ∧
        dist (odd index) (even index.succ) ≤ radius) :
    ShortChain.alternating
        (M := M) radius count even odd firstFine =
      ShortChain.alternating
        (M := M) radius count even odd secondFine := by
  induction count with
  | zero =>
      simp only [ShortChain.alternating]
  | succ count inductionHypothesis =>
      simp only [ShortChain.alternating]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem alternating_heq_of_eq
    (radius : ℝ) (count : ℕ)
    (even even' : Fin (count + 2) → M)
    (odd odd' : Fin (count + 1) → M)
    (fine : ∀ index,
      dist (even index.castSucc) (odd index) ≤ radius ∧
        dist (odd index) (even index.succ) ≤ radius)
    (fine' : ∀ index,
      dist (even' index.castSucc) (odd' index) ≤ radius ∧
        dist (odd' index) (even' index.succ) ≤ radius)
    (heven : even = even') (hodd : odd = odd') :
    HEq
      (ShortChain.alternating
        (M := M) radius count even odd fine)
      (ShortChain.alternating
        (M := M) radius count even' odd' fine') := by
  subst even'
  subst odd'
  exact heq_of_eq
    (ShortChain.alternating_proof_irrel
      (M := M) radius count even odd fine fine')

end ShortChain

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem ContinuousShortChainFamily.alternating_chain
    {P : Type uP} [TopologicalSpace P]
    (radius : ℝ) (count : ℕ)
    (even : P → Fin (count + 2) → M)
    (odd : P → Fin (count + 1) → M)
    (heven : ∀ index, Continuous (fun parameter => even parameter index))
    (hodd : ∀ index, Continuous (fun parameter => odd parameter index))
    (hfine : ∀ parameter index,
      dist (even parameter index.castSucc)
          (odd parameter index) ≤ radius ∧
        dist (odd parameter index)
          (even parameter index.succ) ≤ radius)
    (parameter : P) :
    (ContinuousShortChainFamily.alternating
      (M := M) radius count even odd heven hodd hfine).chain parameter =
      ShortChain.alternating
        (M := M) radius count (even parameter) (odd parameter)
          (hfine parameter) := by
  induction count with
  | zero =>
      rfl
  | succ count inductionHypothesis =>
      simp only [ContinuousShortChainFamily.alternating,
        ContinuousShortChainFamily.chain, ShortChain.alternating]
      congr 2
      apply inductionHypothesis

namespace FillingSampling

open Submission.SphereTheorem.FillingSampling

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Nonempty M] [I.Boundaryless] in
theorem vertexDataLength_le_speed_integral
    (pairCount : ℕ) {base : M}
    (path : FlatPath (I := I) base base) :
    AlternatingBasedBrokenLoop.vertexDataLength
        ((fun index => path (evenTime pairCount index)),
          (fun index => path (oddTime pairCount index))) ≤
      ∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I) path time‖ := by
  let speed : ℝ → ℝ := fun time =>
    ‖curveVelocity (I := I) path time‖
  have hspeedContinuous : Continuous speed :=
    path.speed_continuous
  have hpair : ∀ index : Fin (pairCount + 1),
      dist (path (evenTime pairCount index.castSucc))
          (path (oddTime pairCount index)) +
        dist (path (oddTime pairCount index))
          (path (evenTime pairCount index.succ)) ≤
        ∫ time in
          (evenTime pairCount index.castSucc : ℝ)..
            (evenTime pairCount index.succ : ℝ),
          speed time := by
    intro index
    have hhalfStep :
        0 < 1 / (2 * ((pairCount : ℝ) + 1)) := by
      positivity
    have hstep :
        0 < 1 / ((pairCount : ℝ) + 1) := by
      positivity
    have hfirstMiddle :
        (evenTime pairCount index.castSucc : ℝ) ≤
          (oddTime pairCount index : ℝ) := by
      rw [oddTime_eq_evenTime_add_halfStep]
      linarith
    have hmiddleLast :
        (oddTime pairCount index : ℝ) ≤
          (evenTime pairCount index.succ : ℝ) := by
      rw [oddTime_eq_evenTime_add_halfStep,
        evenTime_succ_eq_add_step]
      have hhalf :
          1 / (2 * ((pairCount : ℝ) + 1)) =
            (1 / ((pairCount : ℝ) + 1)) / 2 := by
        field_simp
      rw [hhalf]
      linarith
    have hfirst :=
      path.dist_le_speed_integral hfirstMiddle
    have hsecond :=
      path.dist_le_speed_integral hmiddleLast
    calc
      dist (path (evenTime pairCount index.castSucc))
            (path (oddTime pairCount index)) +
          dist (path (oddTime pairCount index))
            (path (evenTime pairCount index.succ)) ≤
          (∫ time in
              (evenTime pairCount index.castSucc : ℝ)..
                (oddTime pairCount index : ℝ), speed time) +
            ∫ time in
              (oddTime pairCount index : ℝ)..
                (evenTime pairCount index.succ : ℝ), speed time :=
        add_le_add hfirst hsecond
      _ = ∫ time in
          (evenTime pairCount index.castSucc : ℝ)..
            (evenTime pairCount index.succ : ℝ), speed time :=
        intervalIntegral.integral_add_adjacent_intervals
          (hspeedContinuous.intervalIntegrable _ _)
          (hspeedContinuous.intervalIntegrable _ _)
  let grid : ℕ → ℝ := fun index =>
    2 * (index : ℝ) / (2 * ((pairCount : ℝ) + 1))
  have hgridCurrent : ∀ index : Fin (pairCount + 1),
      (evenTime pairCount index.castSucc : ℝ) = grid index := by
    intro index
    simp only [evenTime, grid]
    rfl
  have hgridNext : ∀ index : Fin (pairCount + 1),
      (evenTime pairCount index.succ : ℝ) = grid (index + 1) := by
    intro index
    simp only [evenTime, grid, Fin.val_succ, Nat.cast_add,
      Nat.cast_one]
  have hgridZero : grid 0 = 0 := by
    simp only [grid, Nat.cast_zero, mul_zero, zero_div]
  have hgridLast : grid (pairCount + 1) = 1 := by
    simp only [grid, Nat.cast_add, Nat.cast_one]
    have hdenominator :
        (2 : ℝ) * ((pairCount : ℝ) + 1) ≠ 0 := by
      positivity
    field_simp
  have hsum :
      (∑ index : Fin (pairCount + 1),
        ∫ time in
          (evenTime pairCount index.castSucc : ℝ)..
            (evenTime pairCount index.succ : ℝ), speed time) =
        ∫ time in (0 : ℝ)..1, speed time := by
    calc
      (∑ index : Fin (pairCount + 1),
          ∫ time in
            (evenTime pairCount index.castSucc : ℝ)..
              (evenTime pairCount index.succ : ℝ), speed time) =
          ∑ index : Fin (pairCount + 1),
            ∫ time in grid index..grid (index + 1),
              speed time := by
        apply Finset.sum_congr rfl
        intro index _
        rw [hgridCurrent index, hgridNext index]
      _ = ∑ index ∈ Finset.range (pairCount + 1),
          ∫ time in grid index..grid (index + 1),
            speed time := by
        exact Fin.sum_univ_eq_sum_range
          (fun index =>
            ∫ time in grid index..grid (index + 1), speed time)
          (pairCount + 1)
      _ = ∫ time in grid 0..grid (pairCount + 1),
          speed time := by
        exact intervalIntegral.sum_integral_adjacent_intervals
          fun _index _ =>
            hspeedContinuous.intervalIntegrable _ _
      _ = ∫ time in (0 : ℝ)..1, speed time := by
        rw [hgridZero, hgridLast]
  unfold AlternatingBasedBrokenLoop.vertexDataLength
  calc
    (∑ index : Fin (pairCount + 1),
        (dist (path (evenTime pairCount index.castSucc))
            (path (oddTime pairCount index)) +
          dist (path (oddTime pairCount index))
            (path (evenTime pairCount index.succ)))) ≤
        ∑ index : Fin (pairCount + 1),
          ∫ time in
            (evenTime pairCount index.castSucc : ℝ)..
              (evenTime pairCount index.succ : ℝ), speed time :=
      Finset.sum_le_sum fun index _ => hpair index
    _ = ∫ time in (0 : ℝ)..1, speed time := hsum

noncomputable def vertexSweepOfBasedFlatPathFamily
    (pairCount : ℕ) {base : M}
    (family : BasedFlatPathFamily (I := I) base) :
    unitInterval →
      AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1) :=
  Submission.SphereTheorem.FillingSampling.vertexSweep pairCount
    (fun input => family.path input.1 input.2)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem continuous_vertexSweepOfBasedFlatPathFamily
    (pairCount : ℕ) {base : M}
    (family : BasedFlatPathFamily (I := I) base) :
    Continuous
      (vertexSweepOfBasedFlatPathFamily
        (M := M) pairCount family) :=
  Submission.SphereTheorem.FillingSampling.continuous_vertexSweep
    pairCount
      (family.continuous_eval.comp
        (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd)))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem vertexSweepOfBasedFlatPathFamily_based
    (pairCount : ℕ) {base : M}
    (family : BasedFlatPathFamily (I := I) base)
    (parameter : unitInterval) :
    AlternatingBasedBrokenLoop.IsBasedVertexData base
      (vertexSweepOfBasedFlatPathFamily
        (M := M) pairCount family parameter) := by
  apply Submission.SphereTheorem.FillingSampling.vertexSweep_based
  · intro current
    exact (family.path current).eventually_source.self_of_nhds
  · intro current
    exact (family.path current).eventually_target.self_of_nhds

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Nonempty M] [I.Boundaryless] in
theorem vertexSweepOfBasedFlatPathFamily_length_le
    (pairCount : ℕ) {base : M}
    (family : BasedFlatPathFamily (I := I) base)
    (parameter : unitInterval) :
    AlternatingBasedBrokenLoop.vertexDataLength
        (vertexSweepOfBasedFlatPathFamily
          (M := M) pairCount family parameter) ≤
      ∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I) (family.path parameter) time‖ := by
  exact vertexDataLength_le_speed_integral
    (I := I) (M := M) pairCount (family.path parameter)

omit [FiniteDimensional ℝ E] [CompleteSpace E]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem exists_fine_vertexSweepOfBasedFlatPathFamily
    {base : M} (edgeBound : ℝ) (hedgeBound : 0 < edgeBound)
    (minimumCount : ℕ)
    (family : BasedFlatPathFamily (I := I) base) :
    ∃ pairCount : ℕ, minimumCount ≤ pairCount ∧
      Continuous
        (vertexSweepOfBasedFlatPathFamily
          (M := M) pairCount family) ∧
      ∀ parameter,
        vertexSweepOfBasedFlatPathFamily
            (M := M) pairCount family parameter ∈
          GlobalReplacement.fineBasedVertexData
            (M := M) (pairCount + 1) base edgeBound := by
  have hsweep : Continuous
      (fun input : unitInterval × unitInterval =>
        family.path input.1 input.2) :=
    family.continuous_eval.comp
      (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))
  apply Submission.SphereTheorem.FillingSampling.exists_fine_vertexSweep
    (M := M) base edgeBound hedgeBound minimumCount
      (fun input => family.path input.1 input.2)
      hsweep
  · intro parameter
    exact (family.path parameter).eventually_source.self_of_nhds
  · intro parameter
    exact (family.path parameter).eventually_target.self_of_nhds

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def alternatingContinuousFamily
    (pairCount : ℕ) (radius : ℝ)
    (vertices : unitInterval →
      AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1))
    (hvertices : Continuous vertices)
    (hfine : ∀ parameter,
      GlobalReplacement.IsFineVertexData radius (vertices parameter)) :
    ContinuousShortChainFamily (M := M) radius
      (fun parameter => (vertices parameter).1 0)
      (fun parameter =>
        (vertices parameter).1 (Fin.last (pairCount + 1))) := by
  apply ContinuousShortChainFamily.alternating radius pairCount
  · intro index
    exact (continuous_apply index).comp hvertices.fst
  · intro index
    exact (continuous_apply index).comp hvertices.snd
  · intro parameter index
    exact hfine parameter index

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem alternatingContinuousFamily_chain_length
    (pairCount : ℕ) (radius : ℝ)
    (vertices : unitInterval →
      AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1))
    (hvertices : Continuous vertices)
    (hfine : ∀ parameter,
      GlobalReplacement.IsFineVertexData radius (vertices parameter))
    (parameter : unitInterval) :
    ((alternatingContinuousFamily
      (M := M) pairCount radius vertices hvertices hfine).chain
        parameter).length =
      AlternatingBasedBrokenLoop.vertexDataLength
        (vertices parameter) := by
  exact ContinuousShortChainFamily.alternating_chain_length
    radius pairCount
      (fun current index => (vertices current).1 index)
      (fun current index => (vertices current).2 index)
      (fun index => (continuous_apply index).comp hvertices.fst)
      (fun index => (continuous_apply index).comp hvertices.snd)
      (fun current index => hfine current index) parameter

structure BasedAlternatingContinuousFamilyData
    (pairCount : ℕ) (base : M) (radius : ℝ)
    (vertices : unitInterval →
      AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1)) where
  family : ContinuousShortChainFamily (M := M) radius
    (fun _ : unitInterval => base) (fun _ : unitInterval => base)
  fine : ∀ parameter,
    GlobalReplacement.IsFineVertexData radius (vertices parameter)
  chain_heq : ∀ parameter,
    HEq (family.chain parameter)
      (ShortChain.alternating
        (M := M) radius pairCount
          (vertices parameter).1 (vertices parameter).2
          (fine parameter))
  chain_length : ∀ parameter,
    (family.chain parameter).length =
      AlternatingBasedBrokenLoop.vertexDataLength (vertices parameter)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def basedAlternatingContinuousFamilyData
    (pairCount : ℕ) (base : M) (radius : ℝ)
    (vertices : unitInterval →
      AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1))
    (hvertices : Continuous vertices)
    (hbased : ∀ parameter,
      AlternatingBasedBrokenLoop.IsBasedVertexData base
        (vertices parameter))
    (hfine : ∀ parameter,
      GlobalReplacement.IsFineVertexData radius (vertices parameter)) :
    BasedAlternatingContinuousFamilyData
      (M := M) pairCount base radius vertices := by
  let family :=
    alternatingContinuousFamily
      (M := M) pairCount radius vertices hvertices hfine
  have hlength : ∀ parameter,
      (family.chain parameter).length =
        AlternatingBasedBrokenLoop.vertexDataLength
          (vertices parameter) :=
    alternatingContinuousFamily_chain_length
      (M := M) pairCount radius vertices hvertices hfine
  have hsource :
      (fun parameter => (vertices parameter).1 0) =
        (fun _ : unitInterval => base) := by
    funext parameter
    exact (hbased parameter).1
  have htarget :
      (fun parameter =>
        (vertices parameter).1 (Fin.last (pairCount + 1))) =
          (fun _ : unitInterval => base) := by
    funext parameter
    exact (hbased parameter).2
  let data : ContinuousShortChainFamily.LengthData
      (M := M) radius
        (fun parameter => (vertices parameter).1 0)
        (fun parameter =>
          (vertices parameter).1 (Fin.last (pairCount + 1)))
        (fun parameter =>
          AlternatingBasedBrokenLoop.vertexDataLength
            (vertices parameter)) :=
    ⟨family, hlength⟩
  let rebased := data.rebase hsource htarget
  exact {
    family := rebased.family
    fine := hfine
    chain_heq := by
      intro parameter
      have horiginal :=
        ContinuousShortChainFamily.alternating_chain
          (M := M) radius pairCount
            (fun current index => (vertices current).1 index)
            (fun current index => (vertices current).2 index)
            (fun index => (continuous_apply index).comp hvertices.fst)
            (fun index => (continuous_apply index).comp hvertices.snd)
            (fun current index => hfine current index) parameter
      exact
        (ContinuousShortChainFamily.LengthData.rebase_chain_heq
          data hsource htarget parameter).trans
            (heq_of_eq horiginal)
    chain_length := rebased.chain_length }

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def basedAlternatingContinuousFamily
    (pairCount : ℕ) (base : M) (radius : ℝ)
    (vertices : unitInterval →
      AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1))
    (hvertices : Continuous vertices)
    (hbased : ∀ parameter,
      AlternatingBasedBrokenLoop.IsBasedVertexData base
        (vertices parameter))
    (hfine : ∀ parameter,
      GlobalReplacement.IsFineVertexData radius (vertices parameter)) :
    ContinuousShortChainFamily (M := M) radius
      (fun _ : unitInterval => base) (fun _ : unitInterval => base) :=
  (basedAlternatingContinuousFamilyData
    (M := M) pairCount base radius vertices hvertices hbased hfine).family

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem basedAlternatingContinuousFamily_chain_length
    (pairCount : ℕ) (base : M) (radius : ℝ)
    (vertices : unitInterval →
      AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1))
    (hvertices : Continuous vertices)
    (hbased : ∀ parameter,
      AlternatingBasedBrokenLoop.IsBasedVertexData base
        (vertices parameter))
    (hfine : ∀ parameter,
      GlobalReplacement.IsFineVertexData radius (vertices parameter))
    (parameter : unitInterval) :
    ((basedAlternatingContinuousFamily
      (M := M) pairCount base radius vertices hvertices hbased hfine).chain
        parameter).length =
      AlternatingBasedBrokenLoop.vertexDataLength
        (vertices parameter) :=
  (basedAlternatingContinuousFamilyData
    (M := M) pairCount base radius vertices
      hvertices hbased hfine).chain_length parameter

structure WeightedApproximationData
    (base : M) (sourceFamily : BasedFlatPathFamily (I := I) base) where
  radius : ℝ
  padding : ℝ
  minimumCount : ℕ
  pairCount : ℕ
  minimumCount_le_pairCount : minimumCount ≤ pairCount
  vertices : unitInterval →
    AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1)
  vertices_eq :
    vertices =
      vertexSweepOfBasedFlatPathFamily
        (I := I) (M := M) pairCount sourceFamily
  radius_pos : 0 < radius
  radius_lt_global :
    radius < globalInjectivityRadius (I := I) (M := M)
  padding_pos : 0 < padding
  weightedFamily : ShortChain.WeightedShortChainFamily
    base radius padding radius_pos radius_lt_global padding_pos
  fine : ∀ parameter,
    GlobalReplacement.IsFineVertexData radius (vertices parameter)
  chain_heq : ∀ parameter,
    HEq (weightedFamily.chain parameter)
      (ShortChain.alternating
        (M := M) radius pairCount
          (vertices parameter).1 (vertices parameter).2
          (fine parameter))
  chain_length : ∀ parameter,
    (weightedFamily.chain parameter).length =
      AlternatingBasedBrokenLoop.vertexDataLength (vertices parameter)

noncomputable def weightedApproximationData
    (base : M)
    (family : BasedFlatPathFamily (I := I) base)
    (minimumCount : ℕ)
    (bound : ℝ) (hbound : bound < Real.pi)
    (hglobalPositive :
      0 < globalInjectivityRadius (I := I) (M := M))
    (hspeed : ∀ parameter,
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I) (family.path parameter) time‖) ≤
          bound) :
    WeightedApproximationData (I := I) base family := by
  let margin := Real.pi - bound
  have hmargin : 0 < margin := by
    dsimp only [margin]
    linarith
  let radius :=
    min (globalInjectivityRadius (I := I) (M := M) / 2)
      (margin / 8)
  have hradius : 0 < radius := by
    dsimp only [radius]
    exact lt_min (half_pos hglobalPositive) (div_pos hmargin (by norm_num))
  have hradiusGlobal :
      radius < globalInjectivityRadius (I := I) (M := M) := by
    have hhalf :
        globalInjectivityRadius (I := I) (M := M) / 2 <
          globalInjectivityRadius (I := I) (M := M) := by
      linarith
    exact (min_le_left _ _).trans_lt hhalf
  have hradiusMargin : radius ≤ margin / 8 :=
    min_le_right _ _
  let hexists :=
    exists_fine_vertexSweepOfBasedFlatPathFamily
      (I := I) (M := M) radius hradius minimumCount family
  let pairCount := Classical.choose hexists
  have hchosen := Classical.choose_spec hexists
  have hvertices :
      Continuous
        (vertexSweepOfBasedFlatPathFamily
          (I := I) (M := M) pairCount family) :=
    hchosen.2.1
  have hfineBased : ∀ parameter,
      vertexSweepOfBasedFlatPathFamily
          (I := I) (M := M) pairCount family parameter ∈
        GlobalReplacement.fineBasedVertexData
          (M := M) (pairCount + 1) base radius :=
    hchosen.2.2
  let vertices :=
    vertexSweepOfBasedFlatPathFamily
      (I := I) (M := M) pairCount family
  have hbased : ∀ parameter,
      AlternatingBasedBrokenLoop.IsBasedVertexData base
        (vertices parameter) :=
    fun parameter => (hfineBased parameter).1
  have hfine : ∀ parameter,
      GlobalReplacement.IsFineVertexData radius
        (vertices parameter) :=
    fun parameter => (hfineBased parameter).2
  let data :=
    basedAlternatingContinuousFamilyData
      (M := M) pairCount base radius vertices
        hvertices hbased hfine
  have hcount : 0 < (data.family.edgeCount : ℝ) := by
    exact_mod_cast data.family.edgeCount_pos
  let padding := margin / (4 * (data.family.edgeCount : ℝ))
  have hpadding : 0 < padding := by
    dsimp only [padding]
    positivity
  have hpaddingTotal :
      (data.family.edgeCount : ℝ) * padding = margin / 4 := by
    dsimp only [padding]
    have hcountNe : (data.family.edgeCount : ℝ) ≠ 0 :=
      ne_of_gt hcount
    field_simp
  have hlength : ∀ parameter,
      (data.family.chain parameter).length ≤ bound := by
    intro parameter
    calc
      (data.family.chain parameter).length =
          AlternatingBasedBrokenLoop.vertexDataLength
            (vertices parameter) :=
        data.chain_length parameter
      _ ≤ ∫ time in (0 : ℝ)..1,
          ‖curveVelocity (I := I)
            (family.path parameter) time‖ :=
        vertexSweepOfBasedFlatPathFamily_length_le
          (I := I) (M := M) pairCount family parameter
      _ ≤ bound := hspeed parameter
  have hhalf : ∀ parameter,
      (data.family.chain parameter).augmentedLength padding / 2 +
          radius <
        Real.pi / 2 := by
    intro parameter
    have hradiusTwice : 2 * radius ≤ margin / 4 := by
      linarith
    have hcountEq :
        ((data.family.chain parameter).edgeCount : ℝ) =
          data.family.edgeCount := by
      exact_mod_cast data.family.chain_edgeCount parameter
    unfold ShortChain.augmentedLength
    rw [hcountEq, hpaddingTotal]
    dsimp only [margin] at hmargin ⊢
    linarith [hlength parameter]
  let weighted :=
    data.family.toWeightedFamily
      hradius hradiusGlobal hpadding base hhalf
  exact {
    radius := radius
    padding := padding
    minimumCount := minimumCount
    pairCount := pairCount
    minimumCount_le_pairCount := hchosen.1
    vertices := vertices
    vertices_eq := rfl
    radius_pos := hradius
    radius_lt_global := hradiusGlobal
    padding_pos := hpadding
    weightedFamily := weighted
    fine := hfine
    chain_heq := data.chain_heq
    chain_length := data.chain_length }

omit [CompleteSpace E] [Nonempty M] in
theorem WeightedApproximationData.terminal_eq_const
    {base : M} {sourceFamily : BasedFlatPathFamily (I := I) base}
    (data : WeightedApproximationData
      (I := I) base sourceFamily)
    (hterminal :
      (sourceFamily.path 1).toFun = fun _ => base) :
    (data.weightedFamily.toBasedFlatPathFamily.path 1).toFun =
      fun _ => base := by
  have hlength :
      (data.weightedFamily.chain 1).length = 0 := by
    rw [data.chain_length]
    unfold AlternatingBasedBrokenLoop.vertexDataLength
    apply Finset.sum_eq_zero
    intro index _
    rw [data.vertices_eq]
    change
      dist (sourceFamily.path 1 (evenTime data.pairCount index.castSucc))
          (sourceFamily.path 1 (oddTime data.pairCount index)) +
        dist (sourceFamily.path 1 (oddTime data.pairCount index))
          (sourceFamily.path 1 (evenTime data.pairCount index.succ)) = 0
    rw [hterminal]
    simp only [dist_self, add_zero]
  change
    ((data.weightedFamily.chain 1).toWeightedFlatPath
        data.radius_pos data.radius_lt_global data.padding_pos).toFun =
      fun _ => base
  exact ShortChain.toWeightedFlatPath_eq_const_of_length_eq_zero
    (I := I) data.radius_pos data.radius_lt_global
      data.padding_pos (data.weightedFamily.chain 1) hlength

omit [CompleteSpace E] [Nonempty M] in
theorem shortEdgeFlatPath_eq_geodesic_segment
    (radius : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (p : M) (velocity : TangentSpace I p)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hbound : (last - first) * ‖velocity‖ ≤ radius)
    (hshort :
      dist
          (geodesic (I := I) (M := M) p velocity last)
          (geodesic (I := I) (M := M) p velocity first) ≤
        radius) :
    (shortEdgeFlatPath
      (I := I) radius hradius hglobal
        ⟨(geodesic (I := I) (M := M) p velocity first,
          geodesic (I := I) (M := M) p velocity last), hshort⟩).toFun =
      fun time =>
        geodesic (I := I) (M := M) p velocity
          (first + (last - first) * flatStep time) := by
  let baseState : TangentBundle I M := ⟨p, velocity⟩
  let initial :=
    globalGeodesicOrbit (I := I) (M := M) baseState first
  let duration := last - first
  let candidateState : TangentBundle I M :=
    Submission.GeodesicFlow.fiberScale I duration initial
  have hinitialNorm : ‖initial.2‖ = ‖velocity‖ :=
    globalGeodesicOrbit_snd_norm
      (I := I) (M := M) baseState first
  have hdurationNonnegative : 0 ≤ duration := by
    dsimp only [duration]
    linarith
  have hcandidateBound : ‖candidateState.2‖ ≤ radius := by
    change ‖duration • initial.2‖ ≤ radius
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hdurationNonnegative, hinitialNorm]
    exact hbound
  let candidate :
      ↥(boundedSpeedStates (I := I) (M := M) radius) :=
    ⟨candidateState, hcandidateBound⟩
  let endpoints :
      ↥(ShortEndpointPair.set (M := M) radius) :=
    ⟨(geodesic (I := I) (M := M) p velocity first,
      geodesic (I := I) (M := M) p velocity last), hshort⟩
  have hcandidateBase :
      candidateState.1 =
        geodesic (I := I) (M := M) p velocity first := by
    rfl
  have hcandidateEndpoint :
      expMap (I := I) (M := M) candidateState.1 candidateState.2 =
        geodesic (I := I) (M := M) p velocity last := by
    change
      expMap (I := I) (M := M) initial.1
          (duration • initial.2) =
        (globalGeodesicOrbit
          (I := I) (M := M) baseState last).1
    rw [expMap_smul]
    change
      (globalGeodesicOrbit
        (I := I) (M := M) initial duration).1 =
        (globalGeodesicOrbit
          (I := I) (M := M) baseState last).1
    rw [globalGeodesicOrbit_add]
    congr 2
    dsimp only [duration]
    ring
  have hmap :
      ShortEndpointPair.map
          (I := I) radius hradius hglobal candidate =
        endpoints := by
    apply Subtype.ext
    exact Prod.ext hcandidateBase hcandidateEndpoint
  have htangentState :
      ShortEndpointPair.tangentState
          (I := I) radius hradius hglobal endpoints =
        candidateState :=
    ShortEndpointPair.tangentState_eq_of_map_eq
      (I := I) radius hradius hglobal candidate endpoints hmap
  funext time
  change
    expMap (I := I) (M := M)
        (ShortEndpointPair.tangentState
          (I := I) radius hradius hglobal endpoints).1
        (flatStep time •
          (ShortEndpointPair.tangentState
            (I := I) radius hradius hglobal endpoints).2) =
      geodesic (I := I) (M := M) p velocity
        (first + (last - first) * flatStep time)
  rw [htangentState]
  change
    expMap (I := I) (M := M) initial.1
        (flatStep time • (duration • initial.2)) =
      (globalGeodesicOrbit
        (I := I) (M := M) baseState
          (first + (last - first) * flatStep time)).1
  rw [← mul_smul, expMap_smul]
  change
    (globalGeodesicOrbit
      (I := I) (M := M) initial
        (flatStep time * duration)).1 =
      (globalGeodesicOrbit
        (I := I) (M := M) baseState
          (first + (last - first) * flatStep time)).1
  rw [globalGeodesicOrbit_add]
  congr 2
  dsimp only [duration]
  ring

omit [CompleteSpace E] [Nonempty M] in
noncomputable def scalarEdgeFlatPath (first last : ℝ) :
    FlatPath (I := 𝓘(ℝ, ℝ)) first last where
  toFun := fun time =>
    first + (last - first) * flatStep time
  contMDiff_one := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_const.add
      (contDiff_const.mul flatStep_contDiff)
  eventually_source := by
    filter_upwards [flatStep_eventuallyEq_zero] with time htime
    rw [htime, mul_zero, add_zero]
  eventually_target := by
    filter_upwards [flatStep_eventuallyEq_one] with time htime
    rw [htime, mul_one]
    ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem scalarEdgeFlatPath_mapsTo
    {first last : ℝ} (hfirstLast : first ≤ last) :
    MapsTo (scalarEdgeFlatPath first last)
      (Icc (0 : ℝ) 1) (Icc first last) := by
  intro time htime
  have hstepLower : 0 ≤ flatStep time := by
    calc
      0 = flatStep 0 := flatStep_zero.symm
      _ ≤ flatStep time := flatStep_monotone htime.1
  have hstepUpper : flatStep time ≤ 1 := by
    calc
      flatStep time ≤ flatStep 1 := flatStep_monotone htime.2
      _ = 1 := flatStep_one
  change
    first ≤ first + (last - first) * flatStep time ∧
      first + (last - first) * flatStep time ≤ last
  constructor <;> nlinarith

theorem scalarEdgeFlatPath_monotone
    {first last : ℝ} (hfirstLast : first ≤ last) :
    Monotone (scalarEdgeFlatPath first last) := by
  intro source target hsourceTarget
  change
    first + (last - first) * flatStep source ≤
      first + (last - first) * flatStep target
  simpa only [add_comm] using
    (add_le_add_left
      (mul_le_mul_of_nonneg_left
        (flatStep_monotone hsourceTarget)
        (sub_nonneg.mpr hfirstLast)) first)

structure RadialWeightedChainData
    (p : M) (velocity : TangentSpace I p)
    (radius padding : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hpadding : 0 < padding)
    {source target : M}
    (chain : ShortChain (M := M) radius source target)
    (first last : ℝ) where
  clock : FlatPath (I := 𝓘(ℝ, ℝ)) first last
  clock_mapsTo : MapsTo clock (Icc (0 : ℝ) 1) (Icc first last)
  clock_monotone : Monotone clock
  path_eq : ∀ time,
    chain.toWeightedFlatPath hradius hglobal hpadding time =
      geodesic (I := I) (M := M) p velocity (clock time)

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem radialClock_speed_integral
    (p : M) (velocity : TangentSpace I p)
    {first last : ℝ}
    (clock : FlatPath (I := 𝓘(ℝ, ℝ)) first last)
    (hclock : Monotone clock) :
    (∫ time in (0 : ℝ)..1,
      ‖curveVelocity (I := I)
        (fun current =>
          geodesic (I := I) (M := M) p velocity (clock current))
        time‖) =
      (last - first) * ‖velocity‖ := by
  have hclockContDiff : ContDiff ℝ 1 clock := by
    exact clock.contMDiff_one.contDiff
  have hspeed (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) :
      ‖curveVelocity (I := I)
          (fun current =>
            geodesic (I := I) (M := M) p velocity (clock current))
          time‖ =
        deriv clock time * ‖velocity‖ := by
    rw [norm_curveVelocity_geodesic_comp
      (I := I) p velocity clock time hclockContDiff.contDiffAt]
    rw [abs_of_nonneg (hclock.deriv_nonneg)]
  calc
    (∫ time in (0 : ℝ)..1,
      ‖curveVelocity (I := I)
        (fun current =>
          geodesic (I := I) (M := M) p velocity (clock current))
        time‖) =
        ∫ time in (0 : ℝ)..1,
          deriv clock time * ‖velocity‖ := by
      apply intervalIntegral.integral_congr
      intro time htime
      exact hspeed time (by
        simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using htime)
    _ = (∫ time in (0 : ℝ)..1, deriv clock time) * ‖velocity‖ := by
      exact intervalIntegral.integral_mul_const ‖velocity‖ (deriv clock)
    _ = (clock 1 - clock 0) * ‖velocity‖ := by
      rw [intervalIntegral.integral_deriv_eq_sub'
        clock rfl
          (fun time _ =>
            (hclockContDiff.differentiable (by norm_num)) time)
          (hclockContDiff.continuous_deriv
            (by norm_num)).continuousOn]
    _ = (last - first) * ‖velocity‖ := by
      rw [clock.eventually_target.self_of_nhds,
        clock.eventually_source.self_of_nhds]

omit [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def radialClockSmoothShortExpMapPathLift
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (velocity : TangentSpace I p)
    {last : ℝ}
    (clock : FlatPath (I := 𝓘(ℝ, ℝ)) 0 last)
    (hclock : Monotone clock)
    (hshort :
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I)
          (fun current =>
            geodesic (I := I) (M := M) p velocity (clock current))
          time‖) <
        Real.pi / 2) :
    LongHomotopy.SmoothShortExpMapPathLift
      (I := I) (M := M) p 0 1
        (fun current =>
          geodesic (I := I) (M := M) p velocity (clock current)) := by
  let path : ℝ → M := fun current =>
    geodesic (I := I) (M := M) p velocity (clock current)
  have hclockContDiff : ContDiff ℝ 1 clock :=
    clock.contMDiff_one.contDiff
  have hpath : ContMDiff 𝓘(ℝ, ℝ) I 1 path := by
    change ContMDiff 𝓘(ℝ, ℝ) I 1
      (geodesic (I := I) (M := M) p velocity ∘ clock)
    exact
      (geodesic_contMDiff_two
        (I := I) (M := M) p velocity).of_le
          (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
        |>.comp clock.contMDiff_one
  have hspeed : (fun time =>
      ‖curveVelocity (I := I) path time‖) =
        fun time => |deriv clock time| * ‖velocity‖ := by
    funext time
    exact norm_curveVelocity_geodesic_comp
      (I := I) p velocity clock time hclockContDiff.contDiffAt
  have hspeedIntegrable : IntervalIntegrable
      (fun time => ‖curveVelocity (I := I) path time‖)
      MeasureTheory.volume 0 1 := by
    rw [hspeed]
    exact
      ((hclockContDiff.continuous_deriv (by norm_num)).abs.mul
        continuous_const).intervalIntegrable 0 1
  have htotal :
      last * ‖velocity‖ < Real.pi / 2 := by
    have hintegral :=
      radialClock_speed_integral
        (I := I) p velocity clock hclock
    rw [hintegral] at hshort
    simpa only [sub_zero] using hshort
  let continuousLift :
      LongHomotopy.ContinuousShortExpMapPathLift
        (I := I) (M := M) p 0 1 path := {
    lift := fun time => clock time • velocity
    continuousOn :=
      (clock.contMDiff_one.continuous.smul continuous_const).continuousOn
    first_eq_zero := by
      rw [clock.eventually_source.self_of_nhds, zero_smul]
    expMap_eq := by
      intro time _
      exact expMap_smul (I := I) (M := M) p velocity (clock time)
    norm_lt_pi_div_two := by
      intro time htime
      have hclockNonnegative : 0 ≤ clock time := by
        calc
          0 = clock 0 := clock.eventually_source.self_of_nhds.symm
          _ ≤ clock time := hclock htime.1
      have hclockLast : clock time ≤ last := by
        calc
          clock time ≤ clock 1 := hclock htime.2
          _ = last := clock.eventually_target.self_of_nhds
      calc
        ‖clock time • velocity‖ =
            clock time * ‖velocity‖ := by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg hclockNonnegative]
        _ ≤ last * ‖velocity‖ :=
          mul_le_mul_of_nonneg_right hclockLast (norm_nonneg _)
        _ < Real.pi / 2 := htotal }
  exact continuousLift.toSmooth
    (I := I) (M := M) cov htor hmet hpinch
      hpath hspeedIntegrable hshort

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem radialClockSmoothShortExpMapPathLift_lift
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (velocity : TangentSpace I p)
    {last : ℝ}
    (clock : FlatPath (I := 𝓘(ℝ, ℝ)) 0 last)
    (hclock : Monotone clock)
    (hshort :
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I)
          (fun current =>
            geodesic (I := I) (M := M) p velocity (clock current))
          time‖) <
        Real.pi / 2)
    (time : ℝ) :
    (radialClockSmoothShortExpMapPathLift
      (I := I) (M := M) cov htor hmet hpinch
        p velocity clock hclock hshort).lift time =
      clock time • velocity := by
  rfl

structure ReverseGeodesicData
    (p : M) (velocity : TangentSpace I p) (period : ℝ) where
  backward : TangentSpace I p
  reverse_geodesic : ∀ time,
    geodesic (I := I) (M := M) p backward time =
      geodesic (I := I) (M := M) p velocity (period - time)

omit [CompleteSpace E] [Nonempty M] in
noncomputable def reverseGeodesicData
    (p : M) (velocity : TangentSpace I p) (period : ℝ)
    (hreturn :
      geodesic (I := I) (M := M) p velocity period = p) :
    ReverseGeodesicData (I := I) p velocity period := by
  let initial : TangentBundle I M := ⟨p, velocity⟩
  let terminal : TangentBundle I M :=
    globalGeodesicOrbit (I := I) (M := M) initial period
  have hterminalBase : terminal.1 = p := by
    change geodesic (I := I) (M := M) p velocity period = p
    exact hreturn
  let backward : TangentSpace I p :=
    hterminalBase ▸ (-terminal.2)
  have hreverseInitial :
      (⟨p, backward⟩ : TangentBundle I M) =
        Submission.GeodesicFlow.fiberScale I (-1) terminal := by
    apply Bundle.TotalSpace.ext
    · exact hterminalBase.symm
    · simpa only [backward, Submission.GeodesicFlow.fiberScale,
        neg_one_smul] using eqRec_heq hterminalBase (-terminal.2)
  exact {
    backward := backward
    reverse_geodesic := by
      intro time
      change
        (globalGeodesicOrbit (I := I) (M := M)
            (⟨p, backward⟩ : TangentBundle I M) time).1 =
          (globalGeodesicOrbit (I := I) (M := M)
            initial (period - time)).1
      rw [hreverseInitial]
      calc
        (globalGeodesicOrbit (I := I) (M := M)
            (Submission.GeodesicFlow.fiberScale I (-1) terminal)
            time).1 =
            (Submission.GeodesicFlow.fiberScale I (-1)
              (globalGeodesicOrbit (I := I) (M := M)
                terminal (time * (-1)))).1 := by
              simpa only [Submission.GeodesicFlow.fiberScale] using
                congrArg Bundle.TotalSpace.proj
                  (globalGeodesicOrbit_scale
                    (I := I) (M := M) terminal (-1) time)
        _ = (Submission.GeodesicFlow.fiberScale I (-1)
              (globalGeodesicOrbit (I := I) (M := M)
                terminal (-time))).1 := by
              congr 3
              ring
        _ = (globalGeodesicOrbit (I := I) (M := M)
              terminal (-time)).1 := rfl
        _ = (globalGeodesicOrbit (I := I) (M := M)
              initial (-time + period)).1 := by
              exact congrArg Bundle.TotalSpace.proj
                (globalGeodesicOrbit_add
                  (I := I) (M := M) initial period (-time))
        _ = (globalGeodesicOrbit (I := I) (M := M)
              initial (period - time)).1 := by
              congr 2
              ring }

namespace ReverseGeodesicData

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem backward_norm_eq
    {p : M} {velocity : TangentSpace I p} {period : ℝ}
    (data : ReverseGeodesicData (I := I) p velocity period) :
    ‖data.backward‖ = ‖velocity‖ := by
  have hcurves :
      geodesic (I := I) (M := M) p data.backward =
        fun current =>
          geodesic (I := I) (M := M) p velocity (period - current) :=
    funext data.reverse_geodesic
  have hnorms := congrArg
    (fun curve : ℝ → M =>
      ‖curveVelocity (I := I) curve 0‖) hcurves
  have hparameter :
      ContDiffAt ℝ 1 (fun current : ℝ => period - current) 0 := by
    fun_prop
  rw [geodesic_curveVelocity_norm_eq_initial
      (I := I) (M := M) p data.backward 0,
    norm_curveVelocity_geodesic_comp
      (I := I) (M := M) p velocity
        (fun current : ℝ => period - current) 0 hparameter] at hnorms
  have hfunction :
      (fun current : ℝ => period - current) =
        (fun _ => period) - id := by
    funext current
    rfl
  have hderiv :
      deriv (fun current : ℝ => period - current) 0 = -1 := by
    rw [hfunction]
    simpa only [zero_sub] using
      ((hasDerivAt_const (x := (0 : ℝ)) period).sub
        (hasDerivAt_id (0 : ℝ))).deriv
  simpa only [hderiv, abs_neg, abs_one, one_mul] using hnorms

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem backward_ne
    {p : M} {velocity : TangentSpace I p} {period : ℝ}
    (data : ReverseGeodesicData (I := I) p velocity period)
    (hvelocity : velocity ≠ 0) :
    data.backward ≠ velocity := by
  intro hbackward
  let middle := period / 2
  have hcurves :
      geodesic (I := I) (M := M) p velocity =
        fun current =>
          geodesic (I := I) (M := M) p velocity (period - current) := by
    funext current
    calc
      geodesic (I := I) (M := M) p velocity current =
          geodesic (I := I) (M := M) p data.backward current :=
        congrArg
          (fun tangent : TangentSpace I p =>
            geodesic (I := I) (M := M) p tangent current)
          hbackward.symm
      _ = geodesic (I := I) (M := M) p velocity
          (period - current) :=
        data.reverse_geodesic current
  have hvelocities := congrArg
    (fun curve : ℝ → M =>
      curveVelocity (I := I) curve middle) hcurves
  have hparameter :
      ContDiffAt ℝ 1 (fun current : ℝ => period - current) middle := by
    fun_prop
  rw [curveVelocity_geodesic_comp
      (I := I) (M := M) p velocity
        (fun current : ℝ => period - current) middle hparameter]
      at hvelocities
  have hfunction :
      (fun current : ℝ => period - current) =
        (fun _ => period) - id := by
    funext current
    rfl
  have hderiv :
      deriv (fun current : ℝ => period - current) middle = -1 := by
    rw [hfunction]
    simpa only [zero_sub] using
      ((hasDerivAt_const (x := middle) period).sub
        (hasDerivAt_id middle)).deriv
  have hmiddle : period - middle = middle := by
    dsimp only [middle]
    ring
  rw [hderiv, neg_one_smul, hmiddle] at hvelocities
  have hvelocityMiddle :
      curveVelocity (I := I)
        (geodesic (I := I) (M := M) p velocity) middle = 0 :=
    by
      let middleVelocity :=
        curveVelocity (I := I)
          (geodesic (I := I) (M := M) p velocity) middle
      have hdouble : (2 : ℝ) • middleVelocity = 0 := by
        rw [two_smul]
        exact (congrArg (fun tangent => tangent + middleVelocity)
          hvelocities).trans (neg_add_cancel middleVelocity)
      exact (smul_eq_zero.mp hdouble).resolve_left (by norm_num)
  have hnorm :=
    geodesic_curveVelocity_norm_eq_initial
      (I := I) (M := M) p velocity middle
  rw [hvelocityMiddle, norm_zero] at hnorm
  exact hvelocity (norm_eq_zero.mp hnorm.symm)

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem smul_ne
    {p : M} {velocity : TangentSpace I p} {period coefficient : ℝ}
    (data : ReverseGeodesicData (I := I) p velocity period)
    (hperiod : 0 < period) (hvelocity : velocity ≠ 0)
    (hcoefficient : coefficient ∈ Icc (0 : ℝ) period) :
    coefficient • velocity ≠
      (period - coefficient) • data.backward := by
  intro hequal
  have hnormEqual := congrArg norm hequal
  have hvelocityNorm : 0 < ‖velocity‖ :=
    norm_pos_iff.mpr hvelocity
  simp only [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hcoefficient.1,
    abs_of_nonneg (sub_nonneg.mpr hcoefficient.2),
    data.backward_norm_eq] at hnormEqual
  have hcoefficientEq :
      coefficient = period - coefficient := by
    nlinarith
  have hcoefficientPos : 0 < coefficient := by
    nlinarith
  have hscaled :
      coefficient • velocity = coefficient • data.backward := by
    calc
      coefficient • velocity =
          (period - coefficient) • data.backward := hequal
      _ = coefficient • data.backward := by rw [← hcoefficientEq]
  have hdifference :
      coefficient • (velocity - data.backward) = 0 := by
    rw [smul_sub, hscaled, sub_self]
  have hvelocityBackward : velocity = data.backward := by
    apply sub_eq_zero.mp
    exact (smul_eq_zero.mp hdifference).resolve_left
      hcoefficientPos.ne'
  exact data.backward_ne hvelocity hvelocityBackward.symm

end ReverseGeodesicData

namespace RadialWeightedChainData

omit [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def prefixSmoothLift
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {p : M} {velocity : TangentSpace I p}
    {radius padding : ℝ}
    {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {hpadding : 0 < padding}
    {source target : M}
    {chain : ShortChain (M := M) radius source target}
    {last : ℝ}
    (data :
      RadialWeightedChainData
        (I := I) p velocity radius padding hradius hglobal hpadding
          chain 0 last)
    (cut : ℝ) (hcut : 0 ≤ cut)
    (hshort :
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I)
          ((chain.toWeightedFlatPath
            hradius hglobal hpadding).prefix cut) time‖) <
        Real.pi / 2) :
    LongHomotopy.SmoothShortExpMapPathLift
      (I := I) (M := M) p 0 1
        ((chain.toWeightedFlatPath
          hradius hglobal hpadding).prefix cut) := by
  let prefixClock := data.clock.prefix cut
  have hprefixClock :
      Monotone prefixClock :=
    data.clock.prefix_monotone data.clock_monotone hcut
  have hpath :
      ((chain.toWeightedFlatPath
        hradius hglobal hpadding).prefix cut).toFun =
        fun time =>
          geodesic (I := I) (M := M) p velocity (prefixClock time) := by
    funext time
    change
      chain.toWeightedFlatPath hradius hglobal hpadding
          (cut * flatStep time) =
        geodesic (I := I) (M := M) p velocity
          (data.clock (cut * flatStep time))
    exact data.path_eq _
  have hradialShort :
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I)
          (fun current =>
            geodesic (I := I) (M := M) p velocity
              (prefixClock current)) time‖) <
        Real.pi / 2 := by
    exact Eq.mp
      (congrArg
        (fun path : ℝ → M =>
          (∫ time in (0 : ℝ)..1,
            ‖curveVelocity (I := I) path time‖) <
              Real.pi / 2)
        hpath) hshort
  let result :=
    radialClockSmoothShortExpMapPathLift
      (I := I) (M := M) cov htor hmet hpinch
        p velocity prefixClock hprefixClock hradialShort
  exact result.castPath hpath.symm

omit [Nonempty M] in
theorem prefixSmoothLift_lift
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {p : M} {velocity : TangentSpace I p}
    {radius padding : ℝ}
    {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {hpadding : 0 < padding}
    {source target : M}
    {chain : ShortChain (M := M) radius source target}
    {last : ℝ}
    (data :
      RadialWeightedChainData
        (I := I) p velocity radius padding hradius hglobal hpadding
          chain 0 last)
    (cut : ℝ) (hcut : 0 ≤ cut)
    (hshort :
      (∫ current in (0 : ℝ)..1,
        ‖curveVelocity (I := I)
          ((chain.toWeightedFlatPath
            hradius hglobal hpadding).prefix cut) current‖) <
        Real.pi / 2)
    (time : ℝ) :
    (data.prefixSmoothLift
      (I := I) (M := M) cov htor hmet hpinch cut hcut hshort).lift time =
      (data.clock.prefix cut) time • velocity := by
  unfold prefixSmoothLift
  rw [LongHomotopy.SmoothShortExpMapPathLift.castPath_lift,
    radialClockSmoothShortExpMapPathLift_lift]

omit [Nonempty M] in
theorem prefixSmoothLift_endpoint
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {p : M} {velocity : TangentSpace I p}
    {radius padding : ℝ}
    {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {hpadding : 0 < padding}
    {source target : M}
    {chain : ShortChain (M := M) radius source target}
    {last : ℝ}
    (data :
      RadialWeightedChainData
        (I := I) p velocity radius padding hradius hglobal hpadding
          chain 0 last)
    (cut : ℝ) (hcut : 0 ≤ cut)
    (hshort :
      (∫ current in (0 : ℝ)..1,
        ‖curveVelocity (I := I)
          ((chain.toWeightedFlatPath
            hradius hglobal hpadding).prefix cut) current‖) <
        Real.pi / 2) :
    (data.prefixSmoothLift
      (I := I) (M := M) cov htor hmet hpinch
        cut hcut hshort).lift 1 =
      data.clock cut • velocity := by
  rw [data.prefixSmoothLift_lift
    (I := I) (M := M) cov htor hmet hpinch
      cut hcut hshort]
  change data.clock (cut * flatStep 1) • velocity =
    data.clock cut • velocity
  rw [flatStep_one, mul_one]

omit [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def reverseSuffixSmoothLift
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {p : M} {velocity : TangentSpace I p}
    {radius padding : ℝ}
    {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {hpadding : 0 < padding}
    {source target : M}
    {chain : ShortChain (M := M) radius source target}
    {period : ℝ}
    (data :
      RadialWeightedChainData
        (I := I) p velocity radius padding hradius hglobal hpadding
          chain 0 period)
    (reverse : ReverseGeodesicData (I := I) p velocity period)
    (cut : ℝ) (hcut : cut ≤ 1)
    (hshort :
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I)
          ((chain.toWeightedFlatPath
            hradius hglobal hpadding).reverseSuffix cut) time‖) <
        Real.pi / 2) :
    LongHomotopy.SmoothShortExpMapPathLift
      (I := I) (M := M) p 0 1
        ((chain.toWeightedFlatPath
          hradius hglobal hpadding).reverseSuffix cut) := by
  let reverseClock := data.clock.reverseFromLast cut
  have hreverseClock :
      Monotone reverseClock :=
    data.clock.reverseFromLast_monotone data.clock_monotone hcut
  have hpath :
      ((chain.toWeightedFlatPath
        hradius hglobal hpadding).reverseSuffix cut).toFun =
        fun time =>
          geodesic (I := I) (M := M) p reverse.backward
            (reverseClock time) := by
    funext time
    let argument := 1 - (1 - cut) * flatStep time
    change
      chain.toWeightedFlatPath hradius hglobal hpadding argument =
        geodesic (I := I) (M := M) p reverse.backward
          (period - data.clock argument)
    rw [data.path_eq, reverse.reverse_geodesic]
    congr 2
    ring
  have hradialShort :
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I)
          (fun current =>
            geodesic (I := I) (M := M) p reverse.backward
              (reverseClock current)) time‖) <
        Real.pi / 2 := by
    exact Eq.mp
      (congrArg
        (fun path : ℝ → M =>
          (∫ time in (0 : ℝ)..1,
            ‖curveVelocity (I := I) path time‖) <
              Real.pi / 2)
        hpath) hshort
  let result :=
    radialClockSmoothShortExpMapPathLift
      (I := I) (M := M) cov htor hmet hpinch
        p reverse.backward reverseClock hreverseClock hradialShort
  exact result.castPath hpath.symm

omit [Nonempty M] in
theorem reverseSuffixSmoothLift_lift
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {p : M} {velocity : TangentSpace I p}
    {radius padding : ℝ}
    {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {hpadding : 0 < padding}
    {source target : M}
    {chain : ShortChain (M := M) radius source target}
    {period : ℝ}
    (data :
      RadialWeightedChainData
        (I := I) p velocity radius padding hradius hglobal hpadding
          chain 0 period)
    (reverse : ReverseGeodesicData (I := I) p velocity period)
    (cut : ℝ) (hcut : cut ≤ 1)
    (hshort :
      (∫ current in (0 : ℝ)..1,
        ‖curveVelocity (I := I)
          ((chain.toWeightedFlatPath
            hradius hglobal hpadding).reverseSuffix cut) current‖) <
        Real.pi / 2)
    (time : ℝ) :
    (data.reverseSuffixSmoothLift
      (I := I) (M := M) cov htor hmet hpinch
        reverse cut hcut hshort).lift time =
      (data.clock.reverseFromLast cut) time •
        reverse.backward := by
  unfold reverseSuffixSmoothLift
  rw [LongHomotopy.SmoothShortExpMapPathLift.castPath_lift,
    radialClockSmoothShortExpMapPathLift_lift]

omit [Nonempty M] in
theorem reverseSuffixSmoothLift_endpoint
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {p : M} {velocity : TangentSpace I p}
    {radius padding : ℝ}
    {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {hpadding : 0 < padding}
    {source target : M}
    {chain : ShortChain (M := M) radius source target}
    {period : ℝ}
    (data :
      RadialWeightedChainData
        (I := I) p velocity radius padding hradius hglobal hpadding
          chain 0 period)
    (reverse : ReverseGeodesicData (I := I) p velocity period)
    (cut : ℝ) (hcut : cut ≤ 1)
    (hshort :
      (∫ current in (0 : ℝ)..1,
        ‖curveVelocity (I := I)
          ((chain.toWeightedFlatPath
            hradius hglobal hpadding).reverseSuffix cut) current‖) <
        Real.pi / 2) :
    (data.reverseSuffixSmoothLift
      (I := I) (M := M) cov htor hmet hpinch
        reverse cut hcut hshort).lift 1 =
      (period - data.clock cut) • reverse.backward := by
  rw [data.reverseSuffixSmoothLift_lift
    (I := I) (M := M) cov htor hmet hpinch
      reverse cut hcut hshort]
  change
    (period -
      data.clock (1 - (1 - cut) * flatStep 1)) • reverse.backward =
        (period - data.clock cut) • reverse.backward
  have hargument : 1 - (1 - cut) * 1 = cut := by ring
  rw [flatStep_one, hargument]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def castLast
    {p : M} {velocity : TangentSpace I p}
    {radius padding : ℝ}
    {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {hpadding : 0 < padding}
    {source target : M}
    {chain : ShortChain (M := M) radius source target}
    {first last last' : ℝ}
    (data :
      RadialWeightedChainData
        (I := I) p velocity radius padding hradius hglobal hpadding
          chain first last)
    (hlast : last = last') :
    RadialWeightedChainData
      (I := I) p velocity radius padding hradius hglobal hpadding
        chain first last' := by
  subst last'
  exact data

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def transport
    {p : M} {velocity : TangentSpace I p}
    {radius padding : ℝ}
    {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    {hpadding : 0 < padding}
    {source target source' target' : M}
    {chain : ShortChain (M := M) radius source target}
    {chain' : ShortChain (M := M) radius source' target'}
    {first last first' last' : ℝ}
    (data :
      RadialWeightedChainData
        (I := I) p velocity radius padding hradius hglobal hpadding
          chain first last)
    (hsource : source = source') (htarget : target = target')
    (hfirst : first = first') (hlast : last = last')
    (hchain : HEq chain chain') :
    RadialWeightedChainData
      (I := I) p velocity radius padding hradius hglobal hpadding
        chain' first' last' := by
  subst source'
  subst target'
  subst first'
  subst last'
  cases hchain
  exact data

omit [CompleteSpace E] [Nonempty M] in
noncomputable def edge
    (p : M) (velocity : TangentSpace I p)
    (radius padding : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hpadding : 0 < padding)
    {first last : ℝ} (hfirstNonnegative : 0 ≤ first)
    (hfirstLast : first ≤ last)
    (hbound : (last - first) * ‖velocity‖ ≤ radius) :
    let hshort :
      dist
          (geodesic (I := I) (M := M) p velocity last)
          (geodesic (I := I) (M := M) p velocity first) ≤
        radius := by
      rw [dist_comm]
      simpa only [expMap_smul] using
        (ShortEndpointPair.dist_expMap_smul_le
          (I := I) (M := M) p velocity
            (first := first) (second := last)
            hfirstNonnegative hfirstLast).trans hbound
    RadialWeightedChainData
      (I := I) p velocity radius padding hradius hglobal hpadding
      (.edge hshort) first last := by
  dsimp only
  let hshort :
      dist
          (geodesic (I := I) (M := M) p velocity last)
          (geodesic (I := I) (M := M) p velocity first) ≤
        radius := by
    rw [dist_comm]
    simpa only [expMap_smul] using
      (ShortEndpointPair.dist_expMap_smul_le
        (I := I) (M := M) p velocity
          (first := first) (second := last)
          hfirstNonnegative hfirstLast).trans hbound
  exact {
    clock := scalarEdgeFlatPath first last
    clock_mapsTo := scalarEdgeFlatPath_mapsTo hfirstLast
    clock_monotone := scalarEdgeFlatPath_monotone hfirstLast
    path_eq := by
      intro time
      exact congrFun
        (shortEdgeFlatPath_eq_geodesic_segment
          (I := I) radius hradius hglobal p velocity
            hfirstLast hbound hshort) time }

omit [CompleteSpace E] [Nonempty M] in
noncomputable def cons
    (p : M) (velocity : TangentSpace I p)
    (radius padding : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hpadding : 0 < padding)
    {first middle last : ℝ}
    (hfirstNonnegative : 0 ≤ first)
    (hfirstMiddle : first ≤ middle)
    (hbound : (middle - first) * ‖velocity‖ ≤ radius)
    {tail :
      ShortChain (M := M) radius
        (geodesic (I := I) (M := M) p velocity middle)
        (geodesic (I := I) (M := M) p velocity last)}
    (tailData :
      RadialWeightedChainData
        (I := I) p velocity radius padding hradius hglobal hpadding
          tail middle last) :
    let hshort :
      dist
          (geodesic (I := I) (M := M) p velocity middle)
          (geodesic (I := I) (M := M) p velocity first) ≤
        radius := by
      rw [dist_comm]
      simpa only [expMap_smul] using
        (ShortEndpointPair.dist_expMap_smul_le
          (I := I) (M := M) p velocity
            (first := first) (second := middle)
            hfirstNonnegative hfirstMiddle).trans hbound
    RadialWeightedChainData
      (I := I) p velocity radius padding hradius hglobal hpadding
      (.cons hshort tail) first last := by
  dsimp only
  let hshort :
      dist
          (geodesic (I := I) (M := M) p velocity middle)
          (geodesic (I := I) (M := M) p velocity first) ≤
        radius := by
    rw [dist_comm]
    simpa only [expMap_smul] using
      (ShortEndpointPair.dist_expMap_smul_le
        (I := I) (M := M) p velocity
          (first := first) (second := middle)
          hfirstNonnegative hfirstMiddle).trans hbound
  let firstPath :=
    shortEdgeFlatPath
      (I := I) radius hradius hglobal
        ⟨(geodesic (I := I) (M := M) p velocity first,
          geodesic (I := I) (M := M) p velocity middle), hshort⟩
  let firstClock := scalarEdgeFlatPath first middle
  let firstWeight :=
    dist
      (geodesic (I := I) (M := M) p velocity first)
      (geodesic (I := I) (M := M) p velocity middle) + padding
  let tailWeight := tail.augmentedLength padding
  let totalWeight := firstWeight + tailWeight
  have hfirstWeight : 0 < firstWeight := by
    dsimp only [firstWeight]
    positivity
  have htailWeight : 0 < tailWeight :=
    tail.augmentedLength_pos hpadding
  have htotalWeight : 0 < totalWeight := by
    dsimp only [totalWeight]
    exact add_pos hfirstWeight htailWeight
  let cut := firstWeight / totalWeight
  have hcutPositive : 0 < cut := by
    dsimp only [cut]
    exact div_pos hfirstWeight htotalWeight
  have hcutOne : cut < 1 := by
    dsimp only [cut, totalWeight]
    rw [div_lt_one htotalWeight]
    exact lt_add_of_pos_right firstWeight htailWeight
  let joinedClock :=
    firstClock.joinAt tailData.clock cut hcutPositive hcutOne
  exact {
    clock := joinedClock
    clock_mapsTo := by
      intro time htime
      by_cases hside : time ≤ cut
      · have hscaled :
            time / cut ∈ Icc (0 : ℝ) 1 := by
          constructor
          · exact div_nonneg htime.1 hcutPositive.le
          · exact (div_le_one hcutPositive).2 hside
        rw [show joinedClock time =
            firstClock (time / cut) by
          exact firstClock.joinAt_apply_of_le
            tailData.clock cut hcutPositive hcutOne hside]
        obtain ⟨hfirstValue, hvalueMiddle⟩ :=
          scalarEdgeFlatPath_mapsTo hfirstMiddle hscaled
        have hmiddleLast :
            middle ≤ last :=
          ((tailData.clock_mapsTo
            (show (0 : ℝ) ∈ Icc 0 1 by norm_num)).1).trans
              ((tailData.clock_mapsTo
                (show (0 : ℝ) ∈ Icc 0 1 by norm_num)).2)
        exact ⟨hfirstValue, hvalueMiddle.trans hmiddleLast⟩
      · have hsideStrict : cut < time :=
          lt_of_not_ge hside
        have hscaled :
            (time - cut) / (1 - cut) ∈ Icc (0 : ℝ) 1 := by
          have honeCut : 0 < 1 - cut := sub_pos.mpr hcutOne
          constructor
          · exact div_nonneg (sub_nonneg.mpr hsideStrict.le) honeCut.le
          · apply (div_le_one honeCut).2
            linarith [htime.2]
        rw [show joinedClock time =
            tailData.clock ((time - cut) / (1 - cut)) by
          exact firstClock.joinAt_apply_of_lt
            tailData.clock cut hcutPositive hcutOne hsideStrict]
        obtain ⟨hmiddleValue, hvalueLast⟩ :=
          tailData.clock_mapsTo hscaled
        exact ⟨hfirstMiddle.trans hmiddleValue, hvalueLast⟩
    clock_monotone :=
      firstClock.joinAt_monotone tailData.clock
        (scalarEdgeFlatPath_monotone hfirstMiddle)
        tailData.clock_monotone cut hcutPositive hcutOne
    path_eq := by
      intro time
      by_cases hside : time ≤ cut
      · change
          (firstPath.joinAt
            (tail.toWeightedFlatPath hradius hglobal hpadding)
            cut hcutPositive hcutOne) time =
          geodesic (I := I) (M := M) p velocity
            (joinedClock time)
        rw [firstPath.joinAt_apply_of_le
          (tail.toWeightedFlatPath hradius hglobal hpadding)
          cut hcutPositive hcutOne hside,
          firstClock.joinAt_apply_of_le
            tailData.clock cut hcutPositive hcutOne hside]
        exact congrFun
          (shortEdgeFlatPath_eq_geodesic_segment
            (I := I) radius hradius hglobal p velocity
              hfirstMiddle hbound hshort) (time / cut)
      · have hsideStrict : cut < time :=
          lt_of_not_ge hside
        change
          (firstPath.joinAt
            (tail.toWeightedFlatPath hradius hglobal hpadding)
            cut hcutPositive hcutOne) time =
          geodesic (I := I) (M := M) p velocity
            (joinedClock time)
        rw [firstPath.joinAt_apply_of_lt
          (tail.toWeightedFlatPath hradius hglobal hpadding)
          cut hcutPositive hcutOne hsideStrict,
          firstClock.joinAt_apply_of_lt
            tailData.clock cut hcutPositive hcutOne hsideStrict]
        exact tailData.path_eq ((time - cut) / (1 - cut)) }

end RadialWeightedChainData

theorem evenTime_le_oddTime
    (pairCount : ℕ) (index : Fin (pairCount + 1)) :
    evenTime pairCount index.castSucc ≤ oddTime pairCount index := by
  apply Subtype.coe_le_coe.mp
  change
    2 * (index : ℝ) / (2 * ((pairCount : ℝ) + 1)) ≤
      (2 * (index : ℝ) + 1) / (2 * ((pairCount : ℝ) + 1))
  have hdenominator :
      0 < (2 : ℝ) * ((pairCount : ℝ) + 1) := by
    positivity
  apply (div_le_div_iff_of_pos_right hdenominator).2
  linarith

theorem oddTime_le_evenTime_succ
    (pairCount : ℕ) (index : Fin (pairCount + 1)) :
    oddTime pairCount index ≤ evenTime pairCount index.succ := by
  apply Subtype.coe_le_coe.mp
  simp only [evenTime, oddTime, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  have hdenominator :
      0 < (2 : ℝ) * ((pairCount : ℝ) + 1) := by
    positivity
  apply (div_le_div_iff_of_pos_right hdenominator).2
  linarith

omit [CompleteSpace E] [Nonempty M] in
theorem dist_geodesic_segment_le
    (p : M) (velocity : TangentSpace I p)
    (radius : ℝ) {first last : ℝ}
    (hfirstNonnegative : 0 ≤ first)
    (hfirstLast : first ≤ last)
    (hbound : (last - first) * ‖velocity‖ ≤ radius) :
    dist
        (geodesic (I := I) (M := M) p velocity first)
        (geodesic (I := I) (M := M) p velocity last) ≤
      radius := by
  simpa only [expMap_smul] using
    (ShortEndpointPair.dist_expMap_smul_le
      (I := I) (M := M) p velocity
        (first := first) (second := last)
        hfirstNonnegative hfirstLast).trans hbound

omit [CompleteSpace E] [Nonempty M] in
theorem geodesicAlternatingFine
    (p : M) (velocity : TangentSpace I p)
    (radius : ℝ) (count : ℕ)
    (evenTime : Fin (count + 2) → ℝ)
    (oddTime : Fin (count + 1) → ℝ)
    (hevenNonnegative : ∀ index, 0 ≤ evenTime index)
    (hevenOdd : ∀ index, evenTime index.castSucc ≤ oddTime index)
    (hoddEven : ∀ index, oddTime index ≤ evenTime index.succ)
    (hevenOddBound : ∀ index,
      (oddTime index - evenTime index.castSucc) * ‖velocity‖ ≤ radius)
    (hoddEvenBound : ∀ index,
      (evenTime index.succ - oddTime index) * ‖velocity‖ ≤ radius) :
    ∀ index,
      dist
          (geodesic (I := I) (M := M) p velocity
            (evenTime index.castSucc))
          (geodesic (I := I) (M := M) p velocity
            (oddTime index)) ≤ radius ∧
        dist
          (geodesic (I := I) (M := M) p velocity
            (oddTime index))
          (geodesic (I := I) (M := M) p velocity
            (evenTime index.succ)) ≤ radius := by
  intro index
  exact
    ⟨dist_geodesic_segment_le
        (I := I) p velocity radius
          (hevenNonnegative index.castSucc)
          (hevenOdd index) (hevenOddBound index),
      dist_geodesic_segment_le
        (I := I) p velocity radius
          ((hevenNonnegative index.castSucc).trans (hevenOdd index))
          (hoddEven index) (hoddEvenBound index)⟩

omit [CompleteSpace E] [Nonempty M] in
noncomputable def radialAlternatingData
    (p : M) (velocity : TangentSpace I p)
    (radius padding : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hpadding : 0 < padding) :
    ∀ (count : ℕ)
      (evenTime : Fin (count + 2) → ℝ)
      (oddTime : Fin (count + 1) → ℝ)
      (hevenNonnegative : ∀ index, 0 ≤ evenTime index)
      (hevenOdd : ∀ index, evenTime index.castSucc ≤ oddTime index)
      (hoddEven : ∀ index, oddTime index ≤ evenTime index.succ)
      (hevenOddBound : ∀ index,
        (oddTime index - evenTime index.castSucc) * ‖velocity‖ ≤ radius)
      (hoddEvenBound : ∀ index,
        (evenTime index.succ - oddTime index) * ‖velocity‖ ≤ radius),
      let even := fun index =>
        geodesic (I := I) (M := M) p velocity (evenTime index)
      let odd := fun index =>
        geodesic (I := I) (M := M) p velocity (oddTime index)
      let fine :=
        geodesicAlternatingFine
          (I := I) p velocity radius count evenTime oddTime
            hevenNonnegative hevenOdd hoddEven
            hevenOddBound hoddEvenBound
      RadialWeightedChainData
        (I := I) p velocity radius padding hradius hglobal hpadding
        (ShortChain.alternating
          (M := M) radius count even odd fine)
        (evenTime 0) (evenTime (Fin.last (count + 1)))
  | 0, evenTime, oddTime, hevenNonnegative,
      hevenOdd, hoddEven, hevenOddBound, hoddEvenBound => by
      dsimp only
      let tailData :=
        RadialWeightedChainData.edge
          (I := I) p velocity radius padding
            hradius hglobal hpadding
            (hevenNonnegative 0 |>.trans (hevenOdd 0))
            (hoddEven 0) (hoddEvenBound 0)
      let result :=
        RadialWeightedChainData.cons
          (I := I) p velocity radius padding
            hradius hglobal hpadding
            (hevenNonnegative 0) (hevenOdd 0)
            (hevenOddBound 0) tailData
      have hlast :
          Fin.last (0 + 1) = (0 : Fin 1).succ :=
        rfl
      let desired :=
        ShortChain.alternating
          (M := M) radius 0
            (fun index =>
              geodesic (I := I) (M := M) p velocity (evenTime index))
            (fun index =>
              geodesic (I := I) (M := M) p velocity (oddTime index))
            (geodesicAlternatingFine
              (I := I) p velocity radius 0 evenTime oddTime
                hevenNonnegative hevenOdd hoddEven
                hevenOddBound hoddEvenBound)
      apply result.transport
        (source' := geodesic (I := I) (M := M) p velocity (evenTime 0))
        (target' := geodesic (I := I) (M := M) p velocity
          (evenTime (Fin.last (0 + 1))))
        (chain' := desired)
        (first' := evenTime 0)
        (last' := evenTime (Fin.last (0 + 1)))
      · rfl
      · exact congrArg
          (geodesic (I := I) (M := M) p velocity)
          (congrArg evenTime hlast.symm)
      · rfl
      · exact congrArg evenTime hlast.symm
      · apply heq_of_eq
        simp only [desired, ShortChain.alternating]
  | count + 1, evenTime, oddTime, hevenNonnegative,
      hevenOdd, hoddEven, hevenOddBound, hoddEvenBound => by
      dsimp only
      let shiftedEvenTime : Fin (count + 2) → ℝ :=
        fun index => evenTime index.succ
      let shiftedOddTime : Fin (count + 1) → ℝ :=
        fun index => oddTime index.succ
      have hshiftedEvenNonnegative :
          ∀ index, 0 ≤ shiftedEvenTime index :=
        fun index => hevenNonnegative index.succ
      have hshiftedEvenOdd :
          ∀ index,
            shiftedEvenTime index.castSucc ≤ shiftedOddTime index := by
        intro index
        dsimp only [shiftedEvenTime, shiftedOddTime]
        have hindex :
            index.castSucc.succ = index.succ.castSucc :=
          Fin.ext rfl
        rw [hindex]
        exact hevenOdd index.succ
      have hshiftedOddEven :
          ∀ index,
            shiftedOddTime index ≤ shiftedEvenTime index.succ :=
        fun index => hoddEven index.succ
      have hshiftedEvenOddBound :
          ∀ index,
            (shiftedOddTime index -
                shiftedEvenTime index.castSucc) * ‖velocity‖ ≤ radius := by
        intro index
        dsimp only [shiftedEvenTime, shiftedOddTime]
        have hindex :
            index.castSucc.succ = index.succ.castSucc :=
          Fin.ext rfl
        rw [hindex]
        exact hevenOddBound index.succ
      have hshiftedOddEvenBound :
          ∀ index,
            (shiftedEvenTime index.succ -
                shiftedOddTime index) * ‖velocity‖ ≤ radius :=
        fun index => hoddEvenBound index.succ
      let tailData :=
        radialAlternatingData
          p velocity radius padding hradius hglobal hpadding
            count shiftedEvenTime shiftedOddTime
            hshiftedEvenNonnegative hshiftedEvenOdd hshiftedOddEven
            hshiftedEvenOddBound hshiftedOddEvenBound
      let secondData :=
        RadialWeightedChainData.cons
          (I := I) p velocity radius padding
            hradius hglobal hpadding
            ((hevenNonnegative 0).trans (hevenOdd 0))
            (hoddEven 0) (hoddEvenBound 0) tailData
      let result :=
        RadialWeightedChainData.cons
          (I := I) p velocity radius padding
            hradius hglobal hpadding
            (hevenNonnegative 0) (hevenOdd 0)
            (hevenOddBound 0) secondData
      have hlast :
          (Fin.last (count + 1)).succ =
            Fin.last (count + 1 + 1) :=
        rfl
      let desired :=
        ShortChain.alternating
          (M := M) radius (count + 1)
            (fun index =>
              geodesic (I := I) (M := M) p velocity (evenTime index))
            (fun index =>
              geodesic (I := I) (M := M) p velocity (oddTime index))
            (geodesicAlternatingFine
              (I := I) p velocity radius (count + 1)
                evenTime oddTime hevenNonnegative hevenOdd hoddEven
                hevenOddBound hoddEvenBound)
      apply result.transport
        (source' := geodesic (I := I) (M := M) p velocity (evenTime 0))
        (target' := geodesic (I := I) (M := M) p velocity
          (evenTime (Fin.last (count + 1 + 1))))
        (chain' := desired)
        (first' := evenTime 0)
        (last' := evenTime (Fin.last (count + 1 + 1)))
      · rfl
      · exact congrArg
          (geodesic (I := I) (M := M) p velocity)
          (congrArg evenTime hlast)
      · rfl
      · exact congrArg evenTime hlast
      · apply heq_of_eq
        simp only [desired, ShortChain.alternating,
          shiftedEvenTime, shiftedOddTime]

omit [CompleteSpace E] [Nonempty M] in
noncomputable def BasedAlternatingContinuousFamilyData.geodesicInitialRadialData
    {pairCount : ℕ} {base : M} {radius padding : ℝ}
    {vertices : unitInterval →
      AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1)}
    (family :
      BasedAlternatingContinuousFamilyData
        (M := M) pairCount base radius vertices)
    (p : M) (velocity : TangentSpace I p) (period : ℝ)
    (hperiod : 0 ≤ period)
    (hbase : p = base)
    (hclosed :
      geodesic (I := I) (M := M) p velocity period = base)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hpadding : 0 < padding)
    (hsegment :
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) ≤ radius)
    (hinitial :
      vertices 0 = geodesicVertexData pairCount p velocity period) :
    RadialWeightedChainData
      (I := I) p velocity radius padding
        hradius hglobal hpadding (family.family.chain 0) 0 period := by
  let evenScalar : Fin (pairCount + 2) → ℝ :=
    fun index => period * (evenTime pairCount index : ℝ)
  let oddScalar : Fin (pairCount + 1) → ℝ :=
    fun index => period * (oddTime pairCount index : ℝ)
  have hperiodSpeedNonnegative : 0 ≤ period * ‖velocity‖ :=
    mul_nonneg hperiod (norm_nonneg velocity)
  have hevenNonnegative : ∀ index, 0 ≤ evenScalar index := by
    intro index
    exact mul_nonneg hperiod (evenTime pairCount index).property.1
  have hevenOdd : ∀ index,
      evenScalar index.castSucc ≤ oddScalar index := by
    intro index
    exact mul_le_mul_of_nonneg_left
      (evenTime_le_oddTime pairCount index) hperiod
  have hoddEven : ∀ index,
      oddScalar index ≤ evenScalar index.succ := by
    intro index
    exact mul_le_mul_of_nonneg_left
      (oddTime_le_evenTime_succ pairCount index) hperiod
  have hhalfStep :
      period * ‖velocity‖ /
          (2 * ((pairCount : ℝ) + 1)) ≤ radius := by
    have hdenominator : 0 < (pairCount : ℝ) + 1 := by positivity
    calc
      period * ‖velocity‖ /
          (2 * ((pairCount : ℝ) + 1)) =
          (period * ‖velocity‖ / ((pairCount : ℝ) + 1)) / 2 := by
            field_simp
      _ ≤ period * ‖velocity‖ / ((pairCount : ℝ) + 1) := by
        have hfull :
            0 ≤ period * ‖velocity‖ / ((pairCount : ℝ) + 1) :=
          div_nonneg hperiodSpeedNonnegative hdenominator.le
        linarith
      _ ≤ radius := hsegment
  have hevenOddBound : ∀ index,
      (oddScalar index - evenScalar index.castSucc) * ‖velocity‖ ≤
        radius := by
    intro index
    dsimp only [evenScalar, oddScalar]
    rw [oddTime_eq_evenTime_add_halfStep]
    calc
      (period *
              ((evenTime pairCount index.castSucc : ℝ) +
                1 / (2 * ((pairCount : ℝ) + 1))) -
            period * (evenTime pairCount index.castSucc : ℝ)) *
          ‖velocity‖ =
          period * ‖velocity‖ /
            (2 * ((pairCount : ℝ) + 1)) := by ring
      _ ≤ radius := hhalfStep
  have hoddEvenBound : ∀ index,
      (evenScalar index.succ - oddScalar index) * ‖velocity‖ ≤
        radius := by
    intro index
    dsimp only [evenScalar, oddScalar, evenTime, oddTime]
    have hindex :
        ((index.succ : Fin (pairCount + 2)) : ℝ) =
          (index : ℝ) + 1 := by
      norm_num [Fin.val_succ]
    rw [hindex]
    calc
      (period *
              (2 * ((index : ℝ) + 1) /
                (2 * ((pairCount : ℝ) + 1))) -
            period *
              ((2 * (index : ℝ) + 1) /
                (2 * ((pairCount : ℝ) + 1)))) *
          ‖velocity‖ =
          period * ‖velocity‖ /
            (2 * ((pairCount : ℝ) + 1)) := by
              have hdenominator :
                  (2 : ℝ) * ((pairCount : ℝ) + 1) ≠ 0 := by
                positivity
              field_simp
              ring
      _ ≤ radius := hhalfStep
  let direct :=
    radialAlternatingData
      (I := I) p velocity radius padding hradius hglobal hpadding
        pairCount evenScalar oddScalar
        hevenNonnegative hevenOdd hoddEven
        hevenOddBound hoddEvenBound
  have hevenFunction :
      (vertices 0).1 =
        fun index =>
          geodesic (I := I) (M := M) p velocity (evenScalar index) := by
    rw [hinitial]
    rfl
  have hoddFunction :
      (vertices 0).2 =
        fun index =>
          geodesic (I := I) (M := M) p velocity (oddScalar index) := by
    rw [hinitial]
    rfl
  have hvertexDirect :
      HEq
        (ShortChain.alternating
          (M := M) radius pairCount
            (vertices 0).1 (vertices 0).2 (family.fine 0))
        (ShortChain.alternating
          (M := M) radius pairCount
            (fun index =>
              geodesic (I := I) (M := M) p velocity (evenScalar index))
            (fun index =>
              geodesic (I := I) (M := M) p velocity (oddScalar index))
            (geodesicAlternatingFine
              (I := I) p velocity radius pairCount evenScalar oddScalar
                hevenNonnegative hevenOdd hoddEven
                hevenOddBound hoddEvenBound)) :=
    ShortChain.alternating_heq_of_eq
      (M := M) radius pairCount
        (vertices 0).1
        (fun index =>
          geodesic (I := I) (M := M) p velocity (evenScalar index))
        (vertices 0).2
        (fun index =>
          geodesic (I := I) (M := M) p velocity (oddScalar index))
        (family.fine 0)
        (geodesicAlternatingFine
          (I := I) p velocity radius pairCount evenScalar oddScalar
            hevenNonnegative hevenOdd hoddEven
            hevenOddBound hoddEvenBound)
        hevenFunction hoddFunction
  have hfirst : evenScalar 0 = 0 := by
    dsimp only [evenScalar]
    rw [evenTime_zero, Set.Icc.coe_zero, mul_zero]
  have hlast :
      evenScalar (Fin.last (pairCount + 1)) = period := by
    dsimp only [evenScalar]
    rw [evenTime_last, Set.Icc.coe_one, mul_one]
  have hsource :
      geodesic (I := I) (M := M) p velocity (evenScalar 0) = base := by
    rw [hfirst, geodesic_initial]
    exact hbase
  have htarget :
      geodesic (I := I) (M := M) p velocity
          (evenScalar (Fin.last (pairCount + 1))) = base := by
    rw [hlast]
    exact hclosed
  exact direct.transport hsource htarget hfirst hlast
    (hvertexDirect.symm.trans (family.chain_heq 0).symm)

omit [CompleteSpace E] [Nonempty M] in
noncomputable def WeightedApproximationData.initialRadialData
    {base : M} {sourceFamily : BasedFlatPathFamily (I := I) base}
    (data : WeightedApproximationData
      (I := I) base sourceFamily)
    (p : M) (velocity : TangentSpace I p)
    (evenTime : Fin (data.pairCount + 2) → ℝ)
    (oddTime : Fin (data.pairCount + 1) → ℝ)
    (hevenNonnegative : ∀ index, 0 ≤ evenTime index)
    (hevenOdd : ∀ index, evenTime index.castSucc ≤ oddTime index)
    (hoddEven : ∀ index, oddTime index ≤ evenTime index.succ)
    (hevenOddBound : ∀ index,
      (oddTime index - evenTime index.castSucc) * ‖velocity‖ ≤
        data.radius)
    (hoddEvenBound : ∀ index,
      (evenTime index.succ - oddTime index) * ‖velocity‖ ≤
        data.radius)
    (heven : ∀ index,
      (data.vertices 0).1 index =
        geodesic (I := I) (M := M) p velocity (evenTime index))
    (hodd : ∀ index,
      (data.vertices 0).2 index =
        geodesic (I := I) (M := M) p velocity (oddTime index))
    (hsource :
      geodesic (I := I) (M := M) p velocity (evenTime 0) = base)
    (htarget :
      geodesic (I := I) (M := M) p velocity
        (evenTime (Fin.last (data.pairCount + 1))) = base) :
    RadialWeightedChainData
      (I := I) p velocity data.radius data.padding
        data.radius_pos data.radius_lt_global data.padding_pos
        (data.weightedFamily.chain 0)
        (evenTime 0) (evenTime (Fin.last (data.pairCount + 1))) := by
  let direct :=
    radialAlternatingData
      (I := I) p velocity data.radius data.padding
        data.radius_pos data.radius_lt_global data.padding_pos
        data.pairCount evenTime oddTime
        hevenNonnegative hevenOdd hoddEven
        hevenOddBound hoddEvenBound
  let geodesicFine :=
    geodesicAlternatingFine
      (I := I) p velocity data.radius data.pairCount evenTime oddTime
        hevenNonnegative hevenOdd hoddEven
        hevenOddBound hoddEvenBound
  have hevenFunction :
      (data.vertices 0).1 =
        fun index =>
          geodesic (I := I) (M := M) p velocity (evenTime index) :=
    funext heven
  have hoddFunction :
      (data.vertices 0).2 =
        fun index =>
          geodesic (I := I) (M := M) p velocity (oddTime index) :=
    funext hodd
  have hvertexDirect :
      HEq
        (ShortChain.alternating
          (M := M) data.radius data.pairCount
            (data.vertices 0).1 (data.vertices 0).2 (data.fine 0))
        (ShortChain.alternating
          (M := M) data.radius data.pairCount
            (fun index =>
              geodesic (I := I) (M := M) p velocity (evenTime index))
            (fun index =>
              geodesic (I := I) (M := M) p velocity (oddTime index))
            geodesicFine) :=
    ShortChain.alternating_heq_of_eq
      (M := M) data.radius data.pairCount
        (data.vertices 0).1
        (fun index =>
          geodesic (I := I) (M := M) p velocity (evenTime index))
        (data.vertices 0).2
        (fun index =>
          geodesic (I := I) (M := M) p velocity (oddTime index))
        (data.fine 0) geodesicFine hevenFunction hoddFunction
  apply direct.transport hsource htarget rfl rfl
  exact hvertexDirect.symm.trans (data.chain_heq 0).symm

omit [CompleteSpace E] [Nonempty M] in
noncomputable def WeightedApproximationData.initialRadialData_of_clock
    {base : M} {sourceFamily : BasedFlatPathFamily (I := I) base}
    (data : WeightedApproximationData
      (I := I) base sourceFamily)
    (p : M) (velocity : TangentSpace I p) (period : ℝ)
    (_hperiod : 0 ≤ period)
    (clock : FlatPath (I := 𝓘(ℝ, ℝ)) 0 period)
    (hclock : Monotone clock)
    (hbase : p = base)
    (hclosed :
      geodesic (I := I) (M := M) p velocity period = base)
    (hinitial : ∀ time,
      sourceFamily.path 0 time =
        geodesic (I := I) (M := M) p velocity (clock time))
    (hevenOddBound : ∀ index,
      (clock (oddTime data.pairCount index) -
          clock (evenTime data.pairCount index.castSucc)) *
          ‖velocity‖ ≤ data.radius)
    (hoddEvenBound : ∀ index,
      (clock (evenTime data.pairCount index.succ) -
          clock (oddTime data.pairCount index)) *
          ‖velocity‖ ≤ data.radius) :
    RadialWeightedChainData
      (I := I) p velocity data.radius data.padding
        data.radius_pos data.radius_lt_global data.padding_pos
        (data.weightedFamily.chain 0) 0 period := by
  let evenScalar : Fin (data.pairCount + 2) → ℝ :=
    fun index => clock (evenTime data.pairCount index)
  let oddScalar : Fin (data.pairCount + 1) → ℝ :=
    fun index => clock (oddTime data.pairCount index)
  have hevenNonnegative : ∀ index, 0 ≤ evenScalar index := by
    intro index
    calc
      0 = clock 0 := clock.eventually_source.self_of_nhds.symm
      _ ≤ clock (evenTime data.pairCount index) :=
        hclock (evenTime data.pairCount index).property.1
  have hevenOdd : ∀ index,
      evenScalar index.castSucc ≤ oddScalar index := by
    intro index
    exact hclock (evenTime_le_oddTime data.pairCount index)
  have hoddEven : ∀ index,
      oddScalar index ≤ evenScalar index.succ := by
    intro index
    exact hclock (oddTime_le_evenTime_succ data.pairCount index)
  have heven : ∀ index,
      (data.vertices 0).1 index =
        geodesic (I := I) (M := M) p velocity
          (evenScalar index) := by
    intro index
    rw [data.vertices_eq]
    exact hinitial _
  have hodd : ∀ index,
      (data.vertices 0).2 index =
        geodesic (I := I) (M := M) p velocity
          (oddScalar index) := by
    intro index
    rw [data.vertices_eq]
    exact hinitial _
  have hfirstScalar : evenScalar 0 = 0 := by
    dsimp only [evenScalar]
    rw [evenTime_zero, Set.Icc.coe_zero]
    exact clock.eventually_source.self_of_nhds
  have hlastScalar :
      evenScalar (Fin.last (data.pairCount + 1)) = period := by
    dsimp only [evenScalar]
    rw [evenTime_last, Set.Icc.coe_one]
    exact clock.eventually_target.self_of_nhds
  have hsource :
      geodesic (I := I) (M := M) p velocity
          (evenScalar 0) = base := by
    rw [hfirstScalar, geodesic_initial]
    exact hbase
  have htarget :
      geodesic (I := I) (M := M) p velocity
          (evenScalar (Fin.last (data.pairCount + 1))) = base := by
    rw [hlastScalar]
    exact hclosed
  have result :=
    data.initialRadialData p velocity evenScalar oddScalar
      hevenNonnegative hevenOdd hoddEven
      hevenOddBound hoddEvenBound
      heven hodd hsource htarget
  exact result.transport rfl rfl hfirstScalar hlastScalar HEq.rfl

omit [CompleteSpace E] [Nonempty M] in
noncomputable def WeightedApproximationData.initialRadialData_of_geodesic
    {base : M} {sourceFamily : BasedFlatPathFamily (I := I) base}
    (data : WeightedApproximationData
      (I := I) base sourceFamily)
    (p : M) (velocity : TangentSpace I p) (period : ℝ)
    (hperiod : 0 ≤ period)
    (hbase : p = base)
    (hclosed :
      geodesic (I := I) (M := M) p velocity period = base)
    (hinitial : ∀ time,
      sourceFamily.path 0 time =
        geodesic (I := I) (M := M) p velocity
          (period * flatStep time))
    (hevenOddBound : ∀ index,
      (period * flatStep (oddTime data.pairCount index) -
          period * flatStep
            (evenTime data.pairCount index.castSucc)) *
          ‖velocity‖ ≤ data.radius)
    (hoddEvenBound : ∀ index,
      (period * flatStep (evenTime data.pairCount index.succ) -
          period * flatStep (oddTime data.pairCount index)) *
          ‖velocity‖ ≤ data.radius) :
    RadialWeightedChainData
      (I := I) p velocity data.radius data.padding
        data.radius_pos data.radius_lt_global data.padding_pos
        (data.weightedFamily.chain 0) 0 period := by
  let evenScalar : Fin (data.pairCount + 2) → ℝ :=
    fun index => period * flatStep (evenTime data.pairCount index)
  let oddScalar : Fin (data.pairCount + 1) → ℝ :=
    fun index => period * flatStep (oddTime data.pairCount index)
  have hevenNonnegative : ∀ index, 0 ≤ evenScalar index := by
    intro index
    apply mul_nonneg hperiod
    calc
      0 = flatStep 0 := flatStep_zero.symm
      _ ≤ flatStep (evenTime data.pairCount index) :=
        flatStep_monotone (evenTime data.pairCount index).property.1
  have hevenOdd : ∀ index,
      evenScalar index.castSucc ≤ oddScalar index := by
    intro index
    dsimp only [evenScalar, oddScalar]
    exact mul_le_mul_of_nonneg_left
      (flatStep_monotone
        (evenTime_le_oddTime data.pairCount index)) hperiod
  have hoddEven : ∀ index,
      oddScalar index ≤ evenScalar index.succ := by
    intro index
    dsimp only [evenScalar, oddScalar]
    exact mul_le_mul_of_nonneg_left
      (flatStep_monotone
        (oddTime_le_evenTime_succ data.pairCount index)) hperiod
  have heven : ∀ index,
      (data.vertices 0).1 index =
        geodesic (I := I) (M := M) p velocity (evenScalar index) := by
    intro index
    rw [data.vertices_eq]
    change sourceFamily.path 0 (evenTime data.pairCount index) =
      geodesic (I := I) (M := M) p velocity
        (period * flatStep (evenTime data.pairCount index))
    exact hinitial _
  have hodd : ∀ index,
      (data.vertices 0).2 index =
        geodesic (I := I) (M := M) p velocity (oddScalar index) := by
    intro index
    rw [data.vertices_eq]
    change sourceFamily.path 0 (oddTime data.pairCount index) =
      geodesic (I := I) (M := M) p velocity
        (period * flatStep (oddTime data.pairCount index))
    exact hinitial _
  have hfirstScalar : evenScalar 0 = 0 := by
    dsimp only [evenScalar]
    rw [evenTime_zero, Set.Icc.coe_zero, flatStep_zero, mul_zero]
  have hlastScalar :
      evenScalar (Fin.last (data.pairCount + 1)) = period := by
    dsimp only [evenScalar]
    rw [evenTime_last, Set.Icc.coe_one, flatStep_one, mul_one]
  have hsource :
      geodesic (I := I) (M := M) p velocity (evenScalar 0) = base := by
    rw [hfirstScalar]
    simp only [geodesic, globalGeodesicOrbit_initial]
    exact hbase
  have htarget :
      geodesic (I := I) (M := M) p velocity
          (evenScalar (Fin.last (data.pairCount + 1))) = base := by
    rw [hlastScalar]
    exact hclosed
  have result :=
    data.initialRadialData p velocity evenScalar oddScalar
      hevenNonnegative hevenOdd hoddEven
      (by
        intro index
        exact hevenOddBound index)
      (by
        intro index
        exact hoddEvenBound index)
      heven hodd hsource htarget
  exact result.transport rfl rfl hfirstScalar hlastScalar HEq.rfl

structure GeodesicInitialApproximationData
    (base : M) (sourceFamily : BasedFlatPathFamily (I := I) base)
    (p : M) (velocity : TangentSpace I p) (period : ℝ) where
  period_pos : 0 < period
  velocity_ne : velocity ≠ 0
  base_eq : p = base
  return_eq :
    geodesic (I := I) (M := M) p velocity period = base
  approximation :
    WeightedApproximationData (I := I) base sourceFamily
  initialRadial :
    RadialWeightedChainData
      (I := I) p velocity
        approximation.radius approximation.padding
        approximation.radius_pos approximation.radius_lt_global
        approximation.padding_pos
        (approximation.weightedFamily.chain 0) 0 period
  reverse :
    ReverseGeodesicData (I := I) p velocity period

omit [CompleteSpace E] [Nonempty M] in
noncomputable def geodesicInitialApproximationData
    (base : M) (family : BasedFlatPathFamily (I := I) base)
    (p : M) (velocity : TangentSpace I p) (period : ℝ)
    (hperiod : 0 < period) (hvelocity : velocity ≠ 0)
    (hbase : p = base)
    (hclosed :
      geodesic (I := I) (M := M) p velocity period = base)
    (hinitial : ∀ time,
      family.path 0 time =
        geodesic (I := I) (M := M) p velocity
          (period * flatStep time))
    (bound : ℝ) (hbound : bound < Real.pi)
    (hglobalPositive :
      0 < globalInjectivityRadius (I := I) (M := M))
    (hspeed : ∀ parameter,
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I) (family.path parameter) time‖) ≤
          bound) :
    GeodesicInitialApproximationData
      (I := I) base family p velocity period := by
  let margin := Real.pi - bound
  let radius :=
    min (globalInjectivityRadius (I := I) (M := M) / 2)
      (margin / 8)
  have hmargin : 0 < margin := by
    dsimp only [margin]
    linarith
  have hradius : 0 < radius := by
    dsimp only [radius]
    exact lt_min (half_pos hglobalPositive)
      (div_pos hmargin (by norm_num))
  let scale := period * ‖velocity‖
  have hscale : 0 < scale := by
    dsimp only [scale]
    exact mul_pos hperiod (norm_pos_iff.mpr hvelocity)
  let epsilon := radius / scale
  have hepsilon : 0 < epsilon := by
    dsimp only [epsilon]
    exact div_pos hradius hscale
  have huniform :
      UniformContinuousOn flatStep (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      flatStep_contDiff.continuous.continuousOn
  let hdeltaExists :=
    (Metric.uniformContinuousOn_iff.mp huniform) epsilon hepsilon
  let delta := Classical.choose hdeltaExists
  have hdeltaSpec := Classical.choose_spec hdeltaExists
  have hdelta : 0 < delta := hdeltaSpec.1
  have hcontrol := hdeltaSpec.2
  let hminimumExists := exists_nat_one_div_lt hdelta
  let minimumCount := Classical.choose hminimumExists
  have hminimumCount := Classical.choose_spec hminimumExists
  let data :=
    weightedApproximationData
      (I := I) (M := M) base family minimumCount
        bound hbound hglobalPositive hspeed
  have hcountPositive :
      0 < (data.pairCount : ℝ) + 1 := by
    positivity
  have hminimumPositive :
      0 < (minimumCount : ℝ) + 1 := by
    positivity
  have hreciprocal :
      1 / ((data.pairCount : ℝ) + 1) ≤
        1 / ((minimumCount : ℝ) + 1) := by
    apply one_div_le_one_div_of_le hminimumPositive
    exact_mod_cast Nat.add_le_add_right
      data.minimumCount_le_pairCount 1
  have hstep :
      1 / (2 * ((data.pairCount : ℝ) + 1)) < delta := by
    calc
      1 / (2 * ((data.pairCount : ℝ) + 1)) <
          1 / ((data.pairCount : ℝ) + 1) := by
        rw [show
          1 / (2 * ((data.pairCount : ℝ) + 1)) =
            (1 / ((data.pairCount : ℝ) + 1)) / 2 by
              field_simp]
        have honeDiv :
            0 < 1 / ((data.pairCount : ℝ) + 1) :=
          one_div_pos.mpr hcountPositive
        linarith
      _ ≤ 1 / ((minimumCount : ℝ) + 1) := hreciprocal
      _ < delta := hminimumCount
  have hdataRadius : data.radius = radius := by
    rfl
  have hclockBound :
      ∀ {first second : unitInterval},
        first ≤ second → dist first second < delta →
          (period * flatStep second - period * flatStep first) *
              ‖velocity‖ ≤ data.radius := by
    intro first second hfirstSecond hdist
    have hflatOrder :
        flatStep (first : ℝ) ≤ flatStep (second : ℝ) :=
      flatStep_monotone hfirstSecond
    have hflatDist :
        dist (flatStep (first : ℝ)) (flatStep (second : ℝ)) <
          epsilon :=
      hcontrol _ first.property _ second.property (by
        simpa only [Subtype.dist_eq] using hdist)
    have hdifference :
        flatStep (second : ℝ) - flatStep (first : ℝ) < epsilon := by
      calc
        flatStep (second : ℝ) - flatStep (first : ℝ) =
            |flatStep (second : ℝ) - flatStep (first : ℝ)| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hflatOrder)]
        _ = |flatStep (first : ℝ) - flatStep (second : ℝ)| :=
          abs_sub_comm _ _
        _ < epsilon := by
          simpa only [Real.dist_eq] using hflatDist
    have hstrict :
        (period * flatStep (second : ℝ) -
            period * flatStep (first : ℝ)) * ‖velocity‖ < radius := by
      calc
        (period * flatStep (second : ℝ) -
            period * flatStep (first : ℝ)) * ‖velocity‖ =
            (flatStep (second : ℝ) - flatStep (first : ℝ)) * scale := by
          dsimp only [scale]
          ring
        _ < epsilon * scale :=
          mul_lt_mul_of_pos_right hdifference hscale
        _ = radius := by
          dsimp only [epsilon]
          field_simp
    rw [hdataRadius]
    exact hstrict.le
  have hevenOddBound : ∀ index,
      (period * flatStep (oddTime data.pairCount index) -
          period * flatStep
            (evenTime data.pairCount index.castSucc)) *
          ‖velocity‖ ≤ data.radius := by
    intro index
    apply hclockBound
      (evenTime_le_oddTime data.pairCount index)
    simpa only [dist_evenTime_oddTime] using hstep
  have hoddEvenBound : ∀ index,
      (period * flatStep (evenTime data.pairCount index.succ) -
          period * flatStep (oddTime data.pairCount index)) *
          ‖velocity‖ ≤ data.radius := by
    intro index
    apply hclockBound
      (oddTime_le_evenTime_succ data.pairCount index)
    simpa only [dist_oddTime_evenTime_succ] using hstep
  exact {
    period_pos := hperiod
    velocity_ne := hvelocity
    base_eq := hbase
    return_eq := hclosed
    approximation := data
    initialRadial :=
      data.initialRadialData_of_geodesic
        p velocity period hperiod.le hbase hclosed hinitial
          hevenOddBound hoddEvenBound
    reverse := reverseGeodesicData
      (I := I) (M := M) p velocity period
        (hclosed.trans hbase.symm) }

omit [CompleteSpace E] [Nonempty M] in
noncomputable def radialClockInitialApproximationData
    (base : M) (family : BasedFlatPathFamily (I := I) base)
    (p : M) (velocity : TangentSpace I p) (period : ℝ)
    (hperiod : 0 < period) (hvelocity : velocity ≠ 0)
    (clock : FlatPath (I := 𝓘(ℝ, ℝ)) 0 period)
    (hclock : Monotone clock)
    (hbase : p = base)
    (hclosed :
      geodesic (I := I) (M := M) p velocity period = base)
    (hinitial : ∀ time,
      family.path 0 time =
        geodesic (I := I) (M := M) p velocity (clock time))
    (bound : ℝ) (hbound : bound < Real.pi)
    (hglobalPositive :
      0 < globalInjectivityRadius (I := I) (M := M))
    (hspeed : ∀ parameter,
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I) (family.path parameter) time‖) ≤
          bound) :
    GeodesicInitialApproximationData
      (I := I) base family p velocity period := by
  let margin := Real.pi - bound
  let radius :=
    min (globalInjectivityRadius (I := I) (M := M) / 2)
      (margin / 8)
  have hmargin : 0 < margin := by
    dsimp only [margin]
    linarith
  have hradius : 0 < radius := by
    dsimp only [radius]
    exact lt_min (half_pos hglobalPositive)
      (div_pos hmargin (by norm_num))
  let scale := ‖velocity‖
  have hscale : 0 < scale := by
    dsimp only [scale]
    exact norm_pos_iff.mpr hvelocity
  let epsilon := radius / scale
  have hepsilon : 0 < epsilon := by
    dsimp only [epsilon]
    exact div_pos hradius hscale
  have huniform :
      UniformContinuousOn clock (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      clock.contMDiff_one.continuous.continuousOn
  let hdeltaExists :=
    (Metric.uniformContinuousOn_iff.mp huniform) epsilon hepsilon
  let delta := Classical.choose hdeltaExists
  have hdeltaSpec := Classical.choose_spec hdeltaExists
  have hdelta : 0 < delta := hdeltaSpec.1
  have hcontrol := hdeltaSpec.2
  let hminimumExists := exists_nat_one_div_lt hdelta
  let minimumCount := Classical.choose hminimumExists
  have hminimumCount := Classical.choose_spec hminimumExists
  let data :=
    weightedApproximationData
      (I := I) (M := M) base family minimumCount
        bound hbound hglobalPositive hspeed
  have hcountPositive :
      0 < (data.pairCount : ℝ) + 1 := by
    positivity
  have hminimumPositive :
      0 < (minimumCount : ℝ) + 1 := by
    positivity
  have hreciprocal :
      1 / ((data.pairCount : ℝ) + 1) ≤
        1 / ((minimumCount : ℝ) + 1) := by
    apply one_div_le_one_div_of_le hminimumPositive
    exact_mod_cast Nat.add_le_add_right
      data.minimumCount_le_pairCount 1
  have hstep :
      1 / (2 * ((data.pairCount : ℝ) + 1)) < delta := by
    calc
      1 / (2 * ((data.pairCount : ℝ) + 1)) <
          1 / ((data.pairCount : ℝ) + 1) := by
        rw [show
          1 / (2 * ((data.pairCount : ℝ) + 1)) =
            (1 / ((data.pairCount : ℝ) + 1)) / 2 by
              field_simp]
        have honeDiv :
            0 < 1 / ((data.pairCount : ℝ) + 1) :=
          one_div_pos.mpr hcountPositive
        linarith
      _ ≤ 1 / ((minimumCount : ℝ) + 1) := hreciprocal
      _ < delta := hminimumCount
  have hdataRadius : data.radius = radius := by
    rfl
  have hclockBound :
      ∀ {first second : unitInterval},
        first ≤ second → dist first second < delta →
          (clock second - clock first) * ‖velocity‖ ≤
            data.radius := by
    intro first second hfirstSecond hdist
    have hclockOrder :
        clock (first : ℝ) ≤ clock (second : ℝ) :=
      hclock hfirstSecond
    have hclockDist :
        dist (clock (first : ℝ)) (clock (second : ℝ)) <
          epsilon :=
      hcontrol _ first.property _ second.property (by
        simpa only [Subtype.dist_eq] using hdist)
    have hdifference :
        clock (second : ℝ) - clock (first : ℝ) < epsilon := by
      calc
        clock (second : ℝ) - clock (first : ℝ) =
            |clock (second : ℝ) - clock (first : ℝ)| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hclockOrder)]
        _ = |clock (first : ℝ) - clock (second : ℝ)| :=
          abs_sub_comm _ _
        _ < epsilon := by
          simpa only [Real.dist_eq] using hclockDist
    have hstrict :
        (clock (second : ℝ) - clock (first : ℝ)) *
            ‖velocity‖ < radius := by
      calc
        (clock (second : ℝ) - clock (first : ℝ)) *
            ‖velocity‖ =
            (clock (second : ℝ) - clock (first : ℝ)) * scale := by
          rfl
        _ < epsilon * scale :=
          mul_lt_mul_of_pos_right hdifference hscale
        _ = radius := by
          dsimp only [epsilon]
          field_simp
    rw [hdataRadius]
    exact hstrict.le
  have hevenOddBound : ∀ index,
      (clock (oddTime data.pairCount index) -
          clock (evenTime data.pairCount index.castSucc)) *
          ‖velocity‖ ≤ data.radius := by
    intro index
    apply hclockBound
      (evenTime_le_oddTime data.pairCount index)
    simpa only [dist_evenTime_oddTime] using hstep
  have hoddEvenBound : ∀ index,
      (clock (evenTime data.pairCount index.succ) -
          clock (oddTime data.pairCount index)) *
          ‖velocity‖ ≤ data.radius := by
    intro index
    apply hclockBound
      (oddTime_le_evenTime_succ data.pairCount index)
    simpa only [dist_oddTime_evenTime_succ] using hstep
  exact {
    period_pos := hperiod
    velocity_ne := hvelocity
    base_eq := hbase
    return_eq := hclosed
    approximation := data
    initialRadial :=
      data.initialRadialData_of_clock
        p velocity period hperiod.le clock hclock hbase hclosed hinitial
          hevenOddBound hoddEvenBound
    reverse := reverseGeodesicData
      (I := I) (M := M) p velocity period
        (hclosed.trans hbase.symm) }

omit [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def GeodesicInitialApproximationData.firstInitialLift
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {base : M} {sourceFamily : BasedFlatPathFamily (I := I) base}
    {p : M} {velocity : TangentSpace I p} {period : ℝ}
    (data :
      GeodesicInitialApproximationData
        (I := I) base sourceFamily p velocity period) :
    LongHomotopy.SmoothShortExpMapPathLift
      (I := I) (M := M) p 0 1
        ((data.approximation.weightedFamily.toBasedFlatPathFamily).firstFamily
          data.approximation.weightedFamily.balancedCut.cut 0) := by
  let weightedPath :=
    (data.approximation.weightedFamily.chain 0).toWeightedFlatPath
      data.approximation.radius_pos
      data.approximation.radius_lt_global
      data.approximation.padding_pos
  have hshort :
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I)
          (weightedPath.prefix (1 / 2)) time‖) <
        Real.pi / 2 := by
    exact
      data.approximation.weightedFamily.balancedCut.first_speed_lt 0
  change
    LongHomotopy.SmoothShortExpMapPathLift
      (I := I) (M := M) p 0 1
        (weightedPath.prefix (1 / 2))
  exact data.initialRadial.prefixSmoothLift
    (I := I) (M := M) cov htor hmet hpinch
      (1 / 2) (by norm_num) hshort

omit [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def GeodesicInitialApproximationData.secondInitialLift
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {base : M} {sourceFamily : BasedFlatPathFamily (I := I) base}
    {p : M} {velocity : TangentSpace I p} {period : ℝ}
    (data :
      GeodesicInitialApproximationData
        (I := I) base sourceFamily p velocity period) :
    LongHomotopy.SmoothShortExpMapPathLift
      (I := I) (M := M) p 0 1
        ((data.approximation.weightedFamily.toBasedFlatPathFamily).secondFamily
          data.approximation.weightedFamily.balancedCut.cut 0) := by
  let weightedPath :=
    (data.approximation.weightedFamily.chain 0).toWeightedFlatPath
      data.approximation.radius_pos
      data.approximation.radius_lt_global
      data.approximation.padding_pos
  have hshort :
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I)
          (weightedPath.reverseSuffix (1 / 2)) time‖) <
        Real.pi / 2 := by
    exact
      data.approximation.weightedFamily.balancedCut.second_speed_lt 0
  change
    LongHomotopy.SmoothShortExpMapPathLift
      (I := I) (M := M) p 0 1
        (weightedPath.reverseSuffix (1 / 2))
  exact data.initialRadial.reverseSuffixSmoothLift
    (I := I) (M := M) cov htor hmet hpinch data.reverse
      (1 / 2) (by norm_num) hshort

omit [Nonempty M] in
theorem GeodesicInitialApproximationData.firstInitialLift_endpoint
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {base : M} {sourceFamily : BasedFlatPathFamily (I := I) base}
    {p : M} {velocity : TangentSpace I p} {period : ℝ}
    (data :
      GeodesicInitialApproximationData
        (I := I) base sourceFamily p velocity period) :
    (data.firstInitialLift
      (I := I) (M := M) cov htor hmet hpinch).lift 1 =
        data.initialRadial.clock (1 / 2) • velocity := by
  let weightedPath :=
    (data.approximation.weightedFamily.chain 0).toWeightedFlatPath
      data.approximation.radius_pos
      data.approximation.radius_lt_global
      data.approximation.padding_pos
  have hshort :
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I)
          (weightedPath.prefix (1 / 2)) time‖) <
        Real.pi / 2 :=
    data.approximation.weightedFamily.balancedCut.first_speed_lt 0
  change
    (data.initialRadial.prefixSmoothLift
      (I := I) (M := M) cov htor hmet hpinch
        (1 / 2) (by norm_num) hshort).lift 1 =
      data.initialRadial.clock (1 / 2) • velocity
  exact data.initialRadial.prefixSmoothLift_endpoint
    (I := I) (M := M) cov htor hmet hpinch
      (1 / 2) (by norm_num) hshort

omit [Nonempty M] in
theorem GeodesicInitialApproximationData.secondInitialLift_endpoint
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {base : M} {sourceFamily : BasedFlatPathFamily (I := I) base}
    {p : M} {velocity : TangentSpace I p} {period : ℝ}
    (data :
      GeodesicInitialApproximationData
        (I := I) base sourceFamily p velocity period) :
    (data.secondInitialLift
      (I := I) (M := M) cov htor hmet hpinch).lift 1 =
        (period - data.initialRadial.clock (1 / 2)) •
          data.reverse.backward := by
  let weightedPath :=
    (data.approximation.weightedFamily.chain 0).toWeightedFlatPath
      data.approximation.radius_pos
      data.approximation.radius_lt_global
      data.approximation.padding_pos
  have hshort :
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I)
          (weightedPath.reverseSuffix (1 / 2)) time‖) <
        Real.pi / 2 :=
    data.approximation.weightedFamily.balancedCut.second_speed_lt 0
  change
    (data.initialRadial.reverseSuffixSmoothLift
      (I := I) (M := M) cov htor hmet hpinch data.reverse
        (1 / 2) (by norm_num) hshort).lift 1 =
      (period - data.initialRadial.clock (1 / 2)) •
        data.reverse.backward
  exact data.initialRadial.reverseSuffixSmoothLift_endpoint
    (I := I) (M := M) cov htor hmet hpinch data.reverse
      (1 / 2) (by norm_num) hshort

omit [CompleteSpace E] [Nonempty M] in
theorem GeodesicInitialApproximationData.initial_sheets_ne
    {base : M} {sourceFamily : BasedFlatPathFamily (I := I) base}
    {p : M} {velocity : TangentSpace I p} {period : ℝ}
    (data :
      GeodesicInitialApproximationData
        (I := I) base sourceFamily p velocity period) :
    data.initialRadial.clock (1 / 2) • velocity ≠
      (period - data.initialRadial.clock (1 / 2)) •
        data.reverse.backward := by
  apply data.reverse.smul_ne data.period_pos data.velocity_ne
  exact data.initialRadial.clock_mapsTo (by norm_num)

omit [Nonempty M] in
theorem GeodesicInitialApproximationData.obstruct
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {base : M} {sourceFamily : BasedFlatPathFamily (I := I) base}
    {p : M} {velocity : TangentSpace I p} {period : ℝ}
    (data :
      GeodesicInitialApproximationData
        (I := I) base sourceFamily p velocity period)
    (hstart :
      data.initialRadial.clock (1 / 2) • velocity ≠
        (period - data.initialRadial.clock (1 / 2)) •
          data.reverse.backward)
    (hterminal :
      (sourceFamily.path 1).toFun = fun _ => base) :
    False := by
  have hbase : p = base := data.base_eq
  subst p
  apply data.approximation.weightedFamily.balancedCut.obstruct
    (I := I) (M := M) cov htor hmet hpinch base
      (data.firstInitialLift
        (I := I) (M := M) cov htor hmet hpinch)
      (data.secondInitialLift
        (I := I) (M := M) cov htor hmet hpinch)
  · rw [data.firstInitialLift_endpoint
      (I := I) (M := M) cov htor hmet hpinch,
      data.secondInitialLift_endpoint
        (I := I) (M := M) cov htor hmet hpinch]
    exact hstart
  · exact data.approximation.terminal_eq_const hterminal

omit [Nonempty M] in
theorem GeodesicInitialApproximationData.obstruct_of_terminal
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {base : M} {sourceFamily : BasedFlatPathFamily (I := I) base}
    {p : M} {velocity : TangentSpace I p} {period : ℝ}
    (data :
      GeodesicInitialApproximationData
        (I := I) base sourceFamily p velocity period)
    (hterminal :
      (sourceFamily.path 1).toFun = fun _ => base) :
    False :=
  data.obstruct (I := I) (M := M) cov htor hmet hpinch
    (GeodesicInitialApproximationData.initial_sheets_ne
      (I := I) (M := M) data) hterminal

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem CoherentMinimizingGeodesicEdge.reverse_initial_eq_scaled_terminal
    {first second : M}
    (edge : CoherentMinimizingGeodesicEdge (I := I) first second) :
    let initial : TangentBundle I M := ⟨first, edge.forward⟩
    let terminal :=
      globalGeodesicOrbit (I := I) (M := M) initial 1
    (⟨second, edge.backward⟩ : TangentBundle I M) =
      Submission.GeodesicFlow.fiberScale I (-1) terminal := by
  dsimp only
  let initial : TangentBundle I M := ⟨first, edge.forward⟩
  let terminal :=
    globalGeodesicOrbit (I := I) (M := M) initial 1
  have hposition :
      (fun time =>
          (globalGeodesicOrbit (I := I) (M := M)
            (⟨second, edge.backward⟩ : TangentBundle I M) time).1) =ᶠ[𝓝 0]
        (fun time =>
          (globalGeodesicOrbit (I := I) (M := M)
            (Submission.GeodesicFlow.fiberScale I (-1) terminal) time).1) := by
    filter_upwards [] with time
    change
      geodesic (I := I) (M := M) second edge.backward time =
        (globalGeodesicOrbit (I := I) (M := M)
          (Submission.GeodesicFlow.fiberScale I (-1) terminal) time).1
    rw [edge.reverse_geodesic]
    calc
      geodesic (I := I) (M := M) first edge.forward (1 - time) =
          (globalGeodesicOrbit (I := I) (M := M) initial
            (1 - time)).1 := rfl
      _ =
          (globalGeodesicOrbit (I := I) (M := M) terminal (-time)).1 := by
            rw [show (1 - time : ℝ) = -time + 1 by ring]
            exact congrArg Bundle.TotalSpace.proj
              (globalGeodesicOrbit_add
                (I := I) (M := M) initial 1 (-time)).symm
      _ =
          (globalGeodesicOrbit (I := I) (M := M)
            (Submission.GeodesicFlow.fiberScale I (-1) terminal) time).1 := by
            have hscale :=
              globalGeodesicOrbit_scale
                (I := I) (M := M) terminal (-1) time
            calc
              (globalGeodesicOrbit (I := I) (M := M)
                  terminal (-time)).1 =
                  (Submission.GeodesicFlow.fiberScale I (-1)
                    (globalGeodesicOrbit
                      (I := I) (M := M) terminal (-time))).1 := rfl
              _ =
                  (globalGeodesicOrbit (I := I) (M := M)
                    (Submission.GeodesicFlow.fiberScale I (-1) terminal)
                      time).1 := by
                    simpa only [mul_neg, mul_one] using
                      (congrArg Bundle.TotalSpace.proj hscale).symm
  have hstate :=
    globalGeodesicOrbits_eq_at_of_position_eventuallyEq
      (I := I) (M := M)
      (⟨second, edge.backward⟩ : TangentBundle I M)
      (Submission.GeodesicFlow.fiberScale I (-1) terminal) 0 hposition
  simpa only [globalGeodesicOrbit_initial] using hstate

omit [CompleteSpace E] [Nonempty M] in
theorem tangent_eq_of_same_short_half_geodesic
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    {base : M} {first second : TangentSpace I base}
    (hfirst :
      ‖(1 / 2 : ℝ) • first‖ ≤ radius)
    (hsecond :
      ‖(1 / 2 : ℝ) • second‖ ≤ radius)
    (hendpoint :
      geodesic (I := I) (M := M) base first (1 / 2) =
        geodesic (I := I) (M := M) base second (1 / 2)) :
    first = second := by
  let data :=
    expMapRadialBallData_of_lt_globalInjectivityRadius
      (I := I) base radius hradius hglobal
  have hscaled :
      (1 / 2 : ℝ) • first = (1 / 2 : ℝ) • second := by
    apply data.injective hfirst hsecond
    simpa only [expMap_smul] using hendpoint
  have hdouble := congrArg (fun tangent => (2 : ℝ) • tangent) hscaled
  simpa only [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    one_smul] using hdouble

omit [CompleteSpace E] [Nonempty M] in
theorem tangentBundle_eq_of_same_short_half_orbit
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    {first second : TangentBundle I M}
    (hbase : first.1 = second.1)
    (hfirst :
      ‖(1 / 2 : ℝ) • first.2‖ ≤ radius)
    (hsecond :
      ‖(1 / 2 : ℝ) • second.2‖ ≤ radius)
    (hendpoint :
      (globalGeodesicOrbit (I := I) (M := M) first (1 / 2)).1 =
        (globalGeodesicOrbit (I := I) (M := M) second (1 / 2)).1) :
    first = second := by
  rcases first with ⟨firstBase, firstVelocity⟩
  rcases second with ⟨secondBase, secondVelocity⟩
  change firstBase = secondBase at hbase
  subst secondBase
  apply Bundle.TotalSpace.ext
  · rfl
  · apply heq_of_eq
    apply tangent_eq_of_same_short_half_geodesic
      (I := I) (M := M) radius hradius hglobal hfirst hsecond
    exact hendpoint

structure EqualEdgeGeodesicTriple
    (first middle last : M) (edgeLength : ℝ) where
  initial : TangentBundle I M
  base_eq : initial.1 = first
  norm_eq : ‖initial.2‖ = 2 * edgeLength
  midpoint_eq :
    (globalGeodesicOrbit (I := I) (M := M) initial (1 / 2)).1 =
      middle
  endpoint_eq :
    (globalGeodesicOrbit (I := I) (M := M) initial 1).1 =
      last

noncomputable def EqualEdgeGeodesicTriple.ofDistanceAdd
    {first middle last : M} {edgeLength : ℝ}
    (hfirst : first ≠ middle) (hlast : middle ≠ last)
    (hfirstLength : dist first middle = edgeLength)
    (hlastLength : dist middle last = edgeLength)
    (hdistance :
      dist first last = dist first middle + dist middle last) :
    EqualEdgeGeodesicTriple
      (I := I) first middle last edgeLength := by
  let witness :=
    Classical.choose
      (exists_globalGeodesicOrbit_midpoint_of_equal_distance_add
        (I := I) hfirst hlast hdistance
          (hfirstLength.trans hlastLength.symm))
  have hwitness :=
    Classical.choose_spec
      (exists_globalGeodesicOrbit_midpoint_of_equal_distance_add
        (I := I) hfirst hlast hdistance
          (hfirstLength.trans hlastLength.symm))
  exact {
    initial := witness
    base_eq := hwitness.1
    norm_eq := by rw [hwitness.2.1, hfirstLength]
    midpoint_eq := hwitness.2.2.1
    endpoint_eq := hwitness.2.2.2.1 }

omit [CompleteSpace E] [Nonempty M] in
theorem EqualEdgeGeodesicTriple.shifted_initial_eq
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    {first middle last followingFirst followingMiddle next : M}
    {edgeLength : ℝ}
    (current :
      EqualEdgeGeodesicTriple
        (I := I) first middle last edgeLength)
    (following :
      EqualEdgeGeodesicTriple
        (I := I) followingFirst followingMiddle next edgeLength)
    (hbasePoint : middle = followingFirst)
    (hmiddlePoint : last = followingMiddle)
    (hedge : edgeLength ≤ radius) :
    globalGeodesicOrbit (I := I) (M := M)
        current.initial (1 / 2) =
      following.initial := by
  apply tangentBundle_eq_of_same_short_half_orbit
    (I := I) (M := M) radius hradius hglobal
  · rw [current.midpoint_eq, following.base_eq, hbasePoint]
  · rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num),
      globalGeodesicOrbit_snd_norm_eq_initial, current.norm_eq]
    nlinarith
  · rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num),
      following.norm_eq]
    nlinarith
  · calc
      (globalGeodesicOrbit (I := I) (M := M)
          (globalGeodesicOrbit (I := I) (M := M)
            current.initial (1 / 2)) (1 / 2)).1 =
          (globalGeodesicOrbit (I := I) (M := M)
            current.initial 1).1 := by
              simpa only [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num] using
                congrArg Bundle.TotalSpace.proj
                  (globalGeodesicOrbit_add
                    (I := I) (M := M) current.initial (1 / 2) (1 / 2))
      _ = last := current.endpoint_eq
      _ = followingMiddle := hmiddlePoint
      _ =
          (globalGeodesicOrbit (I := I) (M := M)
            following.initial (1 / 2)).1 :=
        following.midpoint_eq.symm

omit [Nonempty M] in
theorem no_uniformly_short_geodesic_contraction
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (base : M) (family : BasedFlatPathFamily (I := I) base)
    (p : M) (velocity : TangentSpace I p) (period : ℝ)
    (hperiod : 0 < period) (hvelocity : velocity ≠ 0)
    (hbase : p = base)
    (hclosed :
      geodesic (I := I) (M := M) p velocity period = base)
    (hinitial : ∀ time,
      family.path 0 time =
        geodesic (I := I) (M := M) p velocity
          (period * flatStep time))
    (hterminal :
      (family.path 1).toFun = fun _ => base)
    (bound : ℝ) (hbound : bound < Real.pi)
    (hglobalPositive :
      0 < globalInjectivityRadius (I := I) (M := M))
    (hspeed : ∀ parameter,
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I) (family.path parameter) time‖) ≤
          bound) :
    False := by
  let data :=
    geodesicInitialApproximationData
      (I := I) (M := M) base family p velocity period
        hperiod hvelocity hbase hclosed hinitial
        bound hbound hglobalPositive hspeed
  exact data.obstruct_of_terminal
    (I := I) (M := M) cov htor hmet hpinch hterminal

omit [Nonempty M] in
theorem no_uniformly_short_radial_polygon_contraction
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (base p : M) (velocity : TangentSpace I p) (period : ℝ)
    (hperiod : 0 < period) (hvelocity : velocity ≠ 0)
    (hbase : p = base)
    (hclosed :
      geodesic (I := I) (M := M) p velocity period = base)
    (radius padding : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hpadding : 0 < padding)
    (family : ContinuousShortChainFamily (M := M) radius
      (fun _ : unitInterval => base) (fun _ : unitInterval => base))
    (initial :
      RadialWeightedChainData
        (I := I) p velocity radius padding
          hradius hglobal hpadding (family.chain 0) 0 period)
    (hterminal : (family.chain 1).length = 0)
    (bound : ℝ) (hbound : bound < Real.pi)
    (hlength : ∀ parameter,
      (family.chain parameter).length ≤ bound) :
    False := by
  let sourceFamily :=
    family.toWeightedBasedFlatPathFamily
      (I := I) hradius hglobal hpadding base
  have hinitial : ∀ time,
      sourceFamily.path 0 time =
        geodesic (I := I) (M := M) p velocity
          (initial.clock time) :=
    initial.path_eq
  have hterminalPath :
      (sourceFamily.path 1).toFun = fun _ => base := by
    change
      ((family.chain 1).toWeightedFlatPath
        hradius hglobal hpadding).toFun = fun _ => base
    exact ShortChain.toWeightedFlatPath_eq_const_of_length_eq_zero
      (I := I) hradius hglobal hpadding
        (family.chain 1) hterminal
  have hspeed : ∀ parameter,
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I)
          (sourceFamily.path parameter) time‖) ≤ bound := by
    intro parameter
    change
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I)
          ((family.chain parameter).toWeightedFlatPath
            hradius hglobal hpadding) time‖) ≤ bound
    rw [ShortChain.speed_integral_toWeightedFlatPath_eq_length
      (I := I) hradius hglobal hpadding]
    exact hlength parameter
  let data :=
    radialClockInitialApproximationData
      (I := I) (M := M) base sourceFamily p velocity period
        hperiod hvelocity initial.clock initial.clock_monotone
        hbase hclosed hinitial bound hbound
        (hradius.trans hglobal) hspeed
  exact data.obstruct_of_terminal
    (I := I) (M := M) cov htor hmet hpinch hterminalPath

omit [Nonempty M] in
theorem exists_pi_le_length_of_radial_polygon_sweep
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {pairCount : ℕ} (base p : M)
    (velocity : TangentSpace I p) (period : ℝ)
    (hperiod : 0 < period) (hvelocity : velocity ≠ 0)
    (hbase : p = base)
    (hclosed :
      geodesic (I := I) (M := M) p velocity period = base)
    (radius padding : ℝ)
    (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (hpadding : 0 < padding)
    (vertices : unitInterval →
      AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1))
    (family :
      BasedAlternatingContinuousFamilyData
        (M := M) pairCount base radius vertices)
    (initial :
      RadialWeightedChainData
        (I := I) p velocity radius padding
          hradius hglobal hpadding (family.family.chain 0) 0 period)
    (hterminal : (family.family.chain 1).length = 0) :
    ∃ parameter,
      Real.pi ≤
        AlternatingBasedBrokenLoop.vertexDataLength
          (vertices parameter) := by
  by_contra hnone
  have hall : ∀ parameter,
      AlternatingBasedBrokenLoop.vertexDataLength
          (vertices parameter) < Real.pi := by
    intro parameter
    exact lt_of_not_ge fun hparameter =>
      hnone ⟨parameter, hparameter⟩
  have hcontinuous :
      Continuous (fun parameter =>
        (family.family.chain parameter).length) :=
    family.family.continuous_length
  obtain ⟨maximum, _, hmaximum⟩ :=
    isCompact_univ.exists_isMaxOn
      (Set.univ_nonempty : (Set.univ : Set unitInterval).Nonempty)
      hcontinuous.continuousOn
  let bound := (family.family.chain maximum).length
  have hbound : bound < Real.pi := by
    dsimp only [bound]
    rw [family.chain_length]
    exact hall maximum
  have hlength : ∀ parameter,
      (family.family.chain parameter).length ≤ bound := by
    intro parameter
    exact hmaximum (Set.mem_univ parameter)
  exact no_uniformly_short_radial_polygon_contraction
    (I := I) (M := M) cov htor hmet hpinch
      base p velocity period hperiod hvelocity hbase hclosed
      radius padding hradius hglobal hpadding
      family.family initial hterminal bound hbound hlength

set_option maxHeartbeats 1000000 in
omit [Nonempty M] in
theorem exists_cycleCritical_pi_le_of_fine_radial_sweep
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {pairCount : ℕ} (base p : M)
    (velocity : TangentSpace I p) (period : ℝ)
    (hperiod : 0 < period) (hvelocity : velocity ≠ 0)
    (hbase : p = base)
    (hclosed :
      geodesic (I := I) (M := M) p velocity period = base)
    (radius edgeBound : ℝ)
    (hradius : 0 < radius) (hedgeBound : 0 < edgeBound)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (initial :
      unitInterval →
        AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1))
    (hinitial : ∀ parameter,
      initial parameter ∈
        GlobalReplacement.fineBasedVertexData
          (M := M) (pairCount + 1) base edgeBound)
    (hcontinuousInitial : Continuous initial)
    (hinitialGeodesic :
      initial 0 = geodesicVertexData pairCount p velocity period)
    (hterminal :
      AlternatingBasedBrokenLoop.vertexDataLength (initial 1) = 0)
    (hsegment :
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) ≤ edgeBound) :
    ∃ vertices ∈
        GlobalReplacement.fineBasedVertexData
          (M := M) (pairCount + 1) base edgeBound,
      GlobalReplacement.IsCycleCritical
          (I := I) radius hradius hglobal vertices ∧
        Real.pi ≤ AlternatingBasedBrokenLoop.vertexDataLength vertices := by
  let compactSet :=
    GlobalReplacement.fineBasedVertexData
      (M := M) (pairCount + 1) base edgeBound
  let replacement :
      AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1) →
        AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1) :=
    GlobalReplacement.replacementCycleVertices
      (I := I) radius hradius hglobal
  let energy :
      AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1) → ℝ :=
    AlternatingBasedBrokenLoop.vertexDataLength
  have hmaps : MapsTo replacement compactSet compactSet := by
    exact GlobalReplacement.replacementCycleVertices_mapsTo_fine
      (I := I) base radius edgeBound hradius hglobal htwo
  have hcontinuousReplacement : ContinuousOn replacement compactSet := by
    exact GlobalReplacement.continuousOn_replacementCycleVertices_fine
      (I := I) base radius edgeBound hradius hglobal htwo
  have hcontinuousEnergy : ContinuousOn energy compactSet := by
    exact (AlternatingBasedBrokenLoop.continuous_vertexDataLength
      (M := M) (pairCount + 1)).continuousOn
  let sequence :=
    ReplacementMinimaxSequence.ofIterate
      initial hinitial hcontinuousInitial
        hcontinuousReplacement hcontinuousEnergy hmaps
  have hedgeRadius : edgeBound ≤ radius := by
    linarith
  have hedgeRadiusStrict : edgeBound < radius := by
    linarith
  have hedgeGlobal :
      edgeBound < globalInjectivityRadius (I := I) (M := M) :=
    hedgeRadiusStrict.trans hglobal
  have hinitialFixed : replacement (initial 0) = initial 0 := by
    rw [hinitialGeodesic]
    exact replacementCycleVertices_geodesicVertexData
      (I := I) pairCount p velocity period radius hperiod.le
        hradius hglobal (hsegment.trans hedgeRadius)
  have hsliceInitial : ∀ index,
      sequence.slice index 0 = initial 0 := by
    intro index
    induction index with
    | zero =>
        rfl
    | succ index induction =>
        rw [show index + 1 = Nat.succ index by omega,
          sequence.next, induction, hinitialFixed]
  have hterminalZero : ∀ index,
      energy (sequence.slice index 1) = 0 := by
    intro index
    induction index with
    | zero =>
        exact hterminal
    | succ index induction =>
        have hcurrent :=
          sequence.slice_mem index 1
        have hle :
            energy (replacement (sequence.slice index 1)) ≤
              energy (sequence.slice index 1) :=
          GlobalReplacement.replacementCycleVertices_length_le_of_fine
            (I := I) base radius edgeBound hradius hglobal htwo
              (sequence.slice index 1) hcurrent.1 hcurrent.2
        have hnonnegative :
            0 ≤ energy (sequence.slice (index + 1) 1) := by
          unfold energy AlternatingBasedBrokenLoop.vertexDataLength
          exact Finset.sum_nonneg fun current _ =>
            add_nonneg dist_nonneg dist_nonneg
        have hleNext :
            energy (sequence.slice (index + 1) 1) ≤
              energy (sequence.slice index 1) := by
          rw [sequence.next]
          exact hle
        rw [induction] at hleNext
        linarith
  have hwidthLower : ∀ index, Real.pi ≤ sequence.width index := by
    intro index
    let vertices := sequence.slice index
    have hverticesContinuous : Continuous vertices := by
      change Continuous (fun parameter =>
        replacement^[index] (initial parameter))
      exact ReplacementMinimaxSequence.continuous_iterate_comp
        initial hinitial hcontinuousInitial
          hcontinuousReplacement hmaps index
    have hverticesMem : ∀ parameter,
        vertices parameter ∈ compactSet :=
      sequence.slice_mem index
    let family :=
      basedAlternatingContinuousFamilyData
        (M := M) pairCount base edgeBound vertices
          hverticesContinuous
          (fun parameter => (hverticesMem parameter).1)
          (fun parameter => (hverticesMem parameter).2)
    have hverticesInitial :
        vertices 0 = geodesicVertexData pairCount p velocity period := by
      calc
        vertices 0 = initial 0 := hsliceInitial index
        _ = geodesicVertexData pairCount p velocity period :=
          hinitialGeodesic
    let radial :=
      family.geodesicInitialRadialData
        (I := I) p velocity period hperiod.le hbase hclosed
          hedgeBound hedgeGlobal hedgeBound hsegment hverticesInitial
    have hfamilyTerminal : (family.family.chain 1).length = 0 := by
      rw [family.chain_length]
      exact hterminalZero index
    obtain ⟨parameter, hparameter⟩ :=
      exists_pi_le_length_of_radial_polygon_sweep
        (I := I) (M := M) cov htor hmet hpinch
          base p velocity period hperiod hvelocity hbase hclosed
          edgeBound edgeBound hedgeBound hedgeGlobal hedgeBound
          vertices family radial hfamilyTerminal
    calc
      Real.pi ≤ energy (sequence.slice index parameter) := hparameter
      _ ≤ sequence.width index :=
        sequence.isMaximum index parameter
  obtain ⟨vertices, hvertices, hcritical, hlength⟩ :=
    sequence.exists_critical_limit_of_width_lower
      (GlobalReplacement.isCompact_fineBasedVertexData
        (M := M) (pairCount + 1) base edgeBound)
      hcontinuousReplacement hcontinuousEnergy hmaps
      (by
        intro vertices hvertices
        exact
          GlobalReplacement.replacementCycleVertices_length_le_of_fine
            (I := I) base radius edgeBound hradius hglobal htwo
              vertices hvertices.1 hvertices.2)
      Real.pi hwidthLower
      (GlobalReplacement.IsCycleCritical
        (I := I) radius hradius hglobal)
      (by
        intro vertices hvertices hcritical
        exact
          GlobalReplacement.replacementCycleVertices_length_lt_of_fine_not_critical
            (I := I) base radius edgeBound hradius hglobal htwo
              vertices hvertices.1 hvertices.2 hcritical)
  exact ⟨vertices, hvertices, hcritical, hlength⟩

set_option maxHeartbeats 1000000 in
omit [Nonempty M] in
theorem exists_energyCritical_pi_sq_div_two_le_of_fine_radial_sweep
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {pairCount : ℕ} (base p : M)
    (velocity : TangentSpace I p) (period : ℝ)
    (hperiod : 0 < period) (hvelocity : velocity ≠ 0)
    (hbase : p = base)
    (hclosed :
      geodesic (I := I) (M := M) p velocity period = base)
    (radius edgeBound : ℝ)
    (hradius : 0 < radius) (hedgeBound : 0 < edgeBound)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M))
    (htwo : 2 * edgeBound ≤ radius)
    (initial :
      unitInterval →
        AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1))
    (hinitial : ∀ parameter,
      initial parameter ∈
        GlobalReplacement.fineBasedVertexData
          (M := M) (pairCount + 1) base edgeBound)
    (hcontinuousInitial : Continuous initial)
    (hinitialGeodesic :
      initial 0 = geodesicVertexData pairCount p velocity period)
    (hterminal :
      AlternatingBasedBrokenLoop.vertexDataLength (initial 1) = 0)
    (hsegment :
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) ≤ edgeBound) :
    ∃ vertices ∈
        GlobalReplacement.fineBasedVertexData
          (M := M) (pairCount + 1) base edgeBound,
      GlobalEnergyReplacement.IsEnergyCycleCritical
          (I := I) radius hradius hglobal vertices ∧
        Real.pi ^ 2 / 2 ≤
          GlobalEnergyReplacement.vertexDataEnergy vertices := by
  let compactSet :=
    GlobalReplacement.fineBasedVertexData
      (M := M) (pairCount + 1) base edgeBound
  let replacement :
      AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1) →
        AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1) :=
    GlobalReplacement.replacementCycleVertices
      (I := I) radius hradius hglobal
  have hmaps : MapsTo replacement compactSet compactSet := by
    exact GlobalReplacement.replacementCycleVertices_mapsTo_fine
      (I := I) base radius edgeBound hradius hglobal htwo
  have hcontinuousReplacement : ContinuousOn replacement compactSet := by
    exact GlobalReplacement.continuousOn_replacementCycleVertices_fine
      (I := I) base radius edgeBound hradius hglobal htwo
  have hedgeRadius : edgeBound ≤ radius := by
    linarith
  have hedgeRadiusStrict : edgeBound < radius := by
    linarith
  have hedgeGlobal :
      edgeBound < globalInjectivityRadius (I := I) (M := M) :=
    hedgeRadiusStrict.trans hglobal
  have hinitialFixed : replacement (initial 0) = initial 0 := by
    rw [hinitialGeodesic]
    exact replacementCycleVertices_geodesicVertexData
      (I := I) pairCount p velocity period radius hperiod.le
        hradius hglobal (hsegment.trans hedgeRadius)
  have hiterateInitial : ∀ index,
      replacement^[index] (initial 0) = initial 0 := by
    intro index
    induction index with
    | zero => rfl
    | succ index induction =>
        rw [Function.iterate_succ_apply', induction, hinitialFixed]
  have hterminalZero : ∀ index,
      AlternatingBasedBrokenLoop.vertexDataLength
        (replacement^[index] (initial 1)) = 0 := by
    intro index
    induction index with
    | zero => exact hterminal
    | succ index induction =>
        have hcurrent :
            replacement^[index] (initial 1) ∈ compactSet := by
          exact MapsTo.iterate hmaps index (hinitial 1)
        have hle :=
          GlobalReplacement.replacementCycleVertices_length_le_of_fine
            (I := I) base radius edgeBound hradius hglobal htwo
              (replacement^[index] (initial 1)) hcurrent.1 hcurrent.2
        have hnonnegative :
            0 ≤ AlternatingBasedBrokenLoop.vertexDataLength
              (replacement^[index + 1] (initial 1)) := by
          unfold AlternatingBasedBrokenLoop.vertexDataLength
          exact Finset.sum_nonneg fun current _ =>
            add_nonneg dist_nonneg dist_nonneg
        rw [Function.iterate_succ_apply'] at hnonnegative ⊢
        rw [induction] at hle
        linarith
  have hwidthLower : ∀ index : ℕ,
      ∃ parameter : unitInterval,
        Real.pi ^ 2 / 2 ≤
          GlobalEnergyReplacement.vertexDataEnergy
            (replacement^[index] (initial parameter)) := by
    intro index
    let vertices := fun parameter =>
      replacement^[index] (initial parameter)
    have hverticesContinuous : Continuous vertices := by
      exact ReplacementMinimaxSequence.continuous_iterate_comp
        initial hinitial hcontinuousInitial
          hcontinuousReplacement hmaps index
    have hverticesMem : ∀ parameter,
        vertices parameter ∈ compactSet := by
      intro parameter
      exact MapsTo.iterate hmaps index (hinitial parameter)
    let family :=
      basedAlternatingContinuousFamilyData
        (M := M) pairCount base edgeBound vertices
          hverticesContinuous
          (fun parameter => (hverticesMem parameter).1)
          (fun parameter => (hverticesMem parameter).2)
    have hverticesInitial :
        vertices 0 = geodesicVertexData pairCount p velocity period := by
      calc
        vertices 0 = initial 0 := hiterateInitial index
        _ = geodesicVertexData pairCount p velocity period :=
          hinitialGeodesic
    let radial :=
      family.geodesicInitialRadialData
        (I := I) p velocity period hperiod.le hbase hclosed
          hedgeBound hedgeGlobal hedgeBound hsegment hverticesInitial
    have hfamilyTerminal : (family.family.chain 1).length = 0 := by
      rw [family.chain_length]
      exact hterminalZero index
    obtain ⟨parameter, hlength⟩ :=
      exists_pi_le_length_of_radial_polygon_sweep
        (I := I) (M := M) cov htor hmet hpinch
          base p velocity period hperiod hvelocity hbase hclosed
          edgeBound edgeBound hedgeBound hedgeGlobal hedgeBound
          vertices family radial hfamilyTerminal
    have hlengthNonnegative :
        0 ≤ AlternatingBasedBrokenLoop.vertexDataLength
          (vertices parameter) := by
      unfold AlternatingBasedBrokenLoop.vertexDataLength
      exact Finset.sum_nonneg fun current _ =>
        add_nonneg dist_nonneg dist_nonneg
    refine ⟨parameter, ?_⟩
    calc
      Real.pi ^ 2 / 2 ≤
          AlternatingBasedBrokenLoop.vertexDataLength
              (vertices parameter) ^ 2 / 2 := by
        nlinarith [Real.pi_pos, hlengthNonnegative]
      _ ≤ GlobalEnergyReplacement.vertexDataEnergy
          (vertices parameter) :=
        GlobalEnergyReplacement.half_length_sq_le_energy
          (vertices parameter)
  exact GlobalEnergyReplacement.exists_energyCritical_of_fine_sweep_width_lower
    (I := I) base radius edgeBound hradius hglobal htwo
      initial hinitial hcontinuousInitial (Real.pi ^ 2 / 2) hwidthLower

omit [Nonempty M] in
theorem exists_cycleCritical_pi_le_of_closedGeodesicLoop
    [SimplyConnectedSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {curve : ℝ → M} {period length : ℝ}
    (hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length)
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M)) :
    ∃ (pairCount : ℕ)
        (vertices :
          AlternatingBasedBrokenLoop.VertexData
            (M := M) (pairCount + 1)),
      vertices ∈
          GlobalReplacement.fineBasedVertexData
            (M := M) (pairCount + 1) (curve 0) (radius / 4) ∧
        GlobalReplacement.IsCycleCritical
          (I := I) radius hradius hglobal vertices ∧
        Real.pi ≤ AlternatingBasedBrokenLoop.vertexDataLength vertices := by
  obtain ⟨p, velocity, hcurve⟩ := hloop.1
  have hperiodSpeed :
      period * ‖velocity‖ = length :=
    closedGeodesicLoop_period_mul_norm_eq_length
      (I := I) hloop p velocity hcurve
  have hvelocity : velocity ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero, mul_zero] at hperiodSpeed
    linarith [hloop.2.2.1]
  have hbase : p = curve 0 := by
    rw [hcurve, geodesic_initial]
  have hclosed :
      geodesic (I := I) (M := M) p velocity period = curve 0 := by
    rw [← hcurve]
    exact hloop.2.2.2.1.symm
  have hlengthPos : 0 < length := hloop.2.2.1
  have hedgeBoundPos : 0 < radius / 4 := by positivity
  have hratioPos : 0 < (radius / 4) / length :=
    div_pos hedgeBoundPos hlengthPos
  obtain ⟨minimumCount, hminimumCount⟩ :=
    exists_nat_one_div_lt hratioPos
  have hminimumStep :
      length / ((minimumCount : ℝ) + 1) < radius / 4 := by
    calc
      length / ((minimumCount : ℝ) + 1) =
          length * (1 / ((minimumCount : ℝ) + 1)) := by ring
      _ < length * ((radius / 4) / length) :=
        mul_lt_mul_of_pos_left hminimumCount hlengthPos
      _ = radius / 4 := by
        field_simp
  obtain ⟨sweep, hsweep, hsource, htarget, hzero, hone⟩ :=
    exists_closedGeodesicLoop_fillingSweep (I := I) hloop
  obtain ⟨pairCount, hminimum, hvertexSweepContinuous, hvertexSweepFine⟩ :=
    exists_fine_vertexSweep
      (M := M) (curve 0) (radius / 4) hedgeBoundPos
        minimumCount sweep hsweep hsource htarget
  have hcountPositive : 0 < (minimumCount : ℝ) + 1 := by
    positivity
  have hcountOrder :
      (minimumCount : ℝ) + 1 ≤ (pairCount : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hminimum 1
  have hreciprocal :
      1 / ((pairCount : ℝ) + 1) ≤
        1 / ((minimumCount : ℝ) + 1) :=
    one_div_le_one_div_of_le hcountPositive hcountOrder
  have hsegment :
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) ≤ radius / 4 := by
    rw [hperiodSpeed]
    have hstrict : length / ((pairCount : ℝ) + 1) < radius / 4 := by
      calc
        length / ((pairCount : ℝ) + 1) =
            length * (1 / ((pairCount : ℝ) + 1)) := by ring
        _ ≤ length * (1 / ((minimumCount : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hreciprocal hlengthPos.le
        _ = length / ((minimumCount : ℝ) + 1) := by ring
        _ < radius / 4 := hminimumStep
    exact hstrict.le
  have hinitial :
      vertexSweep pairCount sweep 0 =
        geodesicVertexData pairCount p velocity period := by
    apply Prod.ext
    · funext index
      change sweep (0, evenTime pairCount index) =
        geodesic (I := I) (M := M) p velocity
          (period * (evenTime pairCount index : ℝ))
      rw [hzero, hcurve]
    · funext index
      change sweep (0, oddTime pairCount index) =
        geodesic (I := I) (M := M) p velocity
          (period * (oddTime pairCount index : ℝ))
      rw [hzero, hcurve]
  have hterminalVertices :
      vertexSweep pairCount sweep 1 =
        ((fun _ => curve 0), (fun _ => curve 0)) := by
    apply Prod.ext
    · funext index
      exact hone (evenTime pairCount index)
    · funext index
      exact hone (oddTime pairCount index)
  have hterminal :
      AlternatingBasedBrokenLoop.vertexDataLength
          (vertexSweep pairCount sweep 1) = 0 := by
    rw [hterminalVertices]
    unfold AlternatingBasedBrokenLoop.vertexDataLength
    simp
  obtain ⟨vertices, hvertices, hcritical, hlength⟩ :=
    exists_cycleCritical_pi_le_of_fine_radial_sweep
      (I := I) (M := M) cov htor hmet hpinch
        (curve 0) p velocity period hloop.2.1 hvelocity
        hbase hclosed radius (radius / 4) hradius hedgeBoundPos hglobal
        (by linarith)
        (vertexSweep pairCount sweep) hvertexSweepFine
        hvertexSweepContinuous hinitial hterminal hsegment
  exact ⟨pairCount, vertices, hvertices, hcritical, hlength⟩

omit [Nonempty M] in
theorem exists_energyCritical_pi_sq_div_two_le_of_closedGeodesicLoop
    [SimplyConnectedSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {curve : ℝ → M} {period length : ℝ}
    (hloop :
      IsClosedGeodesicLoop (I := I) (M := M) curve period length)
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M)) :
    ∃ (pairCount : ℕ)
        (vertices :
          AlternatingBasedBrokenLoop.VertexData
            (M := M) (pairCount + 1)),
      vertices ∈
          GlobalReplacement.fineBasedVertexData
            (M := M) (pairCount + 1) (curve 0) (radius / 4) ∧
        GlobalEnergyReplacement.IsEnergyCycleCritical
          (I := I) radius hradius hglobal vertices ∧
        Real.pi ^ 2 / 2 ≤
          GlobalEnergyReplacement.vertexDataEnergy vertices := by
  obtain ⟨p, velocity, hcurve⟩ := hloop.1
  have hperiodSpeed :
      period * ‖velocity‖ = length :=
    closedGeodesicLoop_period_mul_norm_eq_length
      (I := I) hloop p velocity hcurve
  have hvelocity : velocity ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero, mul_zero] at hperiodSpeed
    linarith [hloop.2.2.1]
  have hbase : p = curve 0 := by
    rw [hcurve, geodesic_initial]
  have hclosed :
      geodesic (I := I) (M := M) p velocity period = curve 0 := by
    rw [← hcurve]
    exact hloop.2.2.2.1.symm
  have hlengthPos : 0 < length := hloop.2.2.1
  have hedgeBoundPos : 0 < radius / 4 := by positivity
  have hratioPos : 0 < (radius / 4) / length :=
    div_pos hedgeBoundPos hlengthPos
  obtain ⟨minimumCount, hminimumCount⟩ :=
    exists_nat_one_div_lt hratioPos
  have hminimumStep :
      length / ((minimumCount : ℝ) + 1) < radius / 4 := by
    calc
      length / ((minimumCount : ℝ) + 1) =
          length * (1 / ((minimumCount : ℝ) + 1)) := by ring
      _ < length * ((radius / 4) / length) :=
        mul_lt_mul_of_pos_left hminimumCount hlengthPos
      _ = radius / 4 := by
        field_simp
  obtain ⟨sweep, hsweep, hsource, htarget, hzero, hone⟩ :=
    exists_closedGeodesicLoop_fillingSweep (I := I) hloop
  obtain ⟨pairCount, hminimum, hvertexSweepContinuous, hvertexSweepFine⟩ :=
    exists_fine_vertexSweep
      (M := M) (curve 0) (radius / 4) hedgeBoundPos
        minimumCount sweep hsweep hsource htarget
  have hcountPositive : 0 < (minimumCount : ℝ) + 1 := by
    positivity
  have hcountOrder :
      (minimumCount : ℝ) + 1 ≤ (pairCount : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hminimum 1
  have hreciprocal :
      1 / ((pairCount : ℝ) + 1) ≤
        1 / ((minimumCount : ℝ) + 1) :=
    one_div_le_one_div_of_le hcountPositive hcountOrder
  have hsegment :
      period * ‖velocity‖ / ((pairCount : ℝ) + 1) ≤ radius / 4 := by
    rw [hperiodSpeed]
    have hstrict : length / ((pairCount : ℝ) + 1) < radius / 4 := by
      calc
        length / ((pairCount : ℝ) + 1) =
            length * (1 / ((pairCount : ℝ) + 1)) := by ring
        _ ≤ length * (1 / ((minimumCount : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hreciprocal hlengthPos.le
        _ = length / ((minimumCount : ℝ) + 1) := by ring
        _ < radius / 4 := hminimumStep
    exact hstrict.le
  have hinitial :
      vertexSweep pairCount sweep 0 =
        geodesicVertexData pairCount p velocity period := by
    apply Prod.ext
    · funext index
      change sweep (0, evenTime pairCount index) =
        geodesic (I := I) (M := M) p velocity
          (period * (evenTime pairCount index : ℝ))
      rw [hzero, hcurve]
    · funext index
      change sweep (0, oddTime pairCount index) =
        geodesic (I := I) (M := M) p velocity
          (period * (oddTime pairCount index : ℝ))
      rw [hzero, hcurve]
  have hterminalVertices :
      vertexSweep pairCount sweep 1 =
        ((fun _ => curve 0), (fun _ => curve 0)) := by
    apply Prod.ext
    · funext index
      exact hone (evenTime pairCount index)
    · funext index
      exact hone (oddTime pairCount index)
  have hterminal :
      AlternatingBasedBrokenLoop.vertexDataLength
          (vertexSweep pairCount sweep 1) = 0 := by
    rw [hterminalVertices]
    unfold AlternatingBasedBrokenLoop.vertexDataLength
    simp
  obtain ⟨vertices, hvertices, hcritical, henergy⟩ :=
    exists_energyCritical_pi_sq_div_two_le_of_fine_radial_sweep
      (I := I) (M := M) cov htor hmet hpinch
        (curve 0) p velocity period hloop.2.1 hvelocity
        hbase hclosed radius (radius / 4) hradius hedgeBoundPos hglobal
        (by linarith)
        (vertexSweep pairCount sweep) hvertexSweepFine
        hvertexSweepContinuous hinitial hterminal hsegment
  exact ⟨pairCount, vertices, hvertices, hcritical, henergy⟩

structure EnergyCriticalOrbitData
    (base : M) (pairCount : ℕ)
    (radius edgeBound : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M)) where
  vertices :
    AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1)
  based :
    AlternatingBasedBrokenLoop.IsBasedVertexData base vertices
  fine :
    GlobalReplacement.IsFineVertexData edgeBound vertices
  two_edgeBound_le : 2 * edgeBound ≤ radius
  critical :
    GlobalEnergyReplacement.IsEnergyCycleCritical
      (I := I) radius hradius hglobal vertices
  energy_pos :
    0 < GlobalEnergyReplacement.vertexDataEnergy vertices

namespace EnergyCriticalOrbitData

noncomputable def replaced
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal) :
    AlternatingBasedBrokenLoop.VertexData (M := M) (pairCount + 1) :=
  GlobalReplacement.replaceOddVertices
    (I := I) radius hradius hglobal data.vertices

noncomputable def edgeLength
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal) : ℝ :=
  dist (data.replaced.1 0) (data.replaced.2 0)

omit [CompleteSpace E] [Nonempty M] in
theorem edgeLength_pos
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal) :
    0 < data.edgeLength := by
  exact data.critical.replaced_first_edge_pos
    radius edgeBound hradius hglobal data.two_edgeBound_le
      data.fine data.energy_pos

omit [CompleteSpace E] [Nonempty M] in
theorem edgeLength_le_radius
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal) :
    data.edgeLength ≤ radius := by
  have hfine :=
    GlobalReplacement.replaceOddVertices_fine
      (I := I) radius edgeBound hradius hglobal data.two_edgeBound_le
        data.vertices data.fine
  dsimp only [edgeLength]
  exact (hfine 0).1.trans (by linarith [data.two_edgeBound_le])

omit [CompleteSpace E] [Nonempty M] in
theorem cycleCritical
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal) :
    GlobalReplacement.IsCycleCritical
      (I := I) radius hradius hglobal data.replaced :=
  data.critical.replaced_isCycleCritical
    radius edgeBound hradius hglobal data.two_edgeBound_le data.fine

noncomputable def oddTriple
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (index : Fin (pairCount + 1)) :
    EqualEdgeGeodesicTriple
      (I := I)
      (data.replaced.1 index.castSucc)
      (data.replaced.2 index)
      (data.replaced.1 index.succ)
      data.edgeLength := by
  apply EqualEdgeGeodesicTriple.ofDistanceAdd
    (I := I)
  · exact dist_pos.mp
      (GlobalEnergyReplacement.IsEnergyCycleCritical.replaced_left_edge_pos
        radius edgeBound hradius hglobal data.two_edgeBound_le
          data.fine data.critical data.energy_pos index)
  · exact dist_pos.mp
      (GlobalEnergyReplacement.IsEnergyCycleCritical.replaced_right_edge_pos
        radius edgeBound hradius hglobal data.two_edgeBound_le
          data.fine data.critical data.energy_pos index)
  · exact
      GlobalEnergyReplacement.IsEnergyCycleCritical.replaced_left_edge_eq_first
        radius edgeBound hradius hglobal data.two_edgeBound_le
          data.fine data.critical index
  · exact
      GlobalEnergyReplacement.IsEnergyCycleCritical.replaced_right_edge_eq_first
        radius edgeBound hradius hglobal data.two_edgeBound_le
          data.fine data.critical index
  · exact data.cycleCritical.1 index

noncomputable def evenTriple
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (index : Fin pairCount) :
    EqualEdgeGeodesicTriple
      (I := I)
      (data.replaced.2 index.castSucc)
      (data.replaced.1 index.castSucc.succ)
      (data.replaced.2 index.succ)
      data.edgeLength := by
  have hfirstLength :
      dist (data.replaced.2 index.castSucc)
          (data.replaced.1 index.castSucc.succ) =
        data.edgeLength :=
    GlobalEnergyReplacement.IsEnergyCycleCritical.replaced_right_edge_eq_first
      radius edgeBound hradius hglobal data.two_edgeBound_le
        data.fine data.critical index.castSucc
  have hlastLength :
      dist (data.replaced.1 index.castSucc.succ)
          (data.replaced.2 index.succ) =
        data.edgeLength := by
    rw [← hfirstLength]
    exact
      (GlobalEnergyReplacement.IsEnergyCycleCritical.replaced_even_edge_equal
        radius hradius hglobal data.critical index).symm
  apply EqualEdgeGeodesicTriple.ofDistanceAdd
    (I := I)
  · exact dist_pos.mp (hfirstLength.symm ▸ data.edgeLength_pos)
  · exact dist_pos.mp (hlastLength.symm ▸ data.edgeLength_pos)
  · exact hfirstLength
  · exact hlastLength
  · exact data.cycleCritical.2 index

omit [CompleteSpace E] [Nonempty M] in
theorem oddTriple_shift_eq_evenTriple
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (index : Fin pairCount) :
    globalGeodesicOrbit (I := I) (M := M)
        (data.oddTriple index.castSucc).initial (1 / 2) =
      (data.evenTriple index).initial := by
  apply EqualEdgeGeodesicTriple.shifted_initial_eq
    (I := I) (M := M) radius hradius hglobal
      (data.oddTriple index.castSucc) (data.evenTriple index)
  · rfl
  · rfl
  · exact data.edgeLength_le_radius

omit [CompleteSpace E] [Nonempty M] in
theorem evenTriple_shift_eq_nextOddTriple
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (index : Fin pairCount) :
    globalGeodesicOrbit (I := I) (M := M)
        (data.evenTriple index).initial (1 / 2) =
      (data.oddTriple index.succ).initial := by
  apply EqualEdgeGeodesicTriple.shifted_initial_eq
    (I := I) (M := M) radius hradius hglobal
      (data.evenTriple index) (data.oddTriple index.succ)
  · congr 2
  · rfl
  · exact data.edgeLength_le_radius

omit [CompleteSpace E] [Nonempty M] in
theorem oddTriple_step
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (index : Fin pairCount) :
    globalGeodesicOrbit (I := I) (M := M)
        (data.oddTriple index.castSucc).initial 1 =
      (data.oddTriple index.succ).initial := by
  calc
    globalGeodesicOrbit (I := I) (M := M)
        (data.oddTriple index.castSucc).initial 1 =
        globalGeodesicOrbit (I := I) (M := M)
          (globalGeodesicOrbit (I := I) (M := M)
            (data.oddTriple index.castSucc).initial (1 / 2))
          (1 / 2) := by
            simpa only [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num] using
              (globalGeodesicOrbit_add
                (I := I) (M := M)
                (data.oddTriple index.castSucc).initial
                  (1 / 2) (1 / 2)).symm
    _ =
        globalGeodesicOrbit (I := I) (M := M)
          (data.evenTriple index).initial (1 / 2) := by
            rw [data.oddTriple_shift_eq_evenTriple index]
    _ = (data.oddTriple index.succ).initial :=
      data.evenTriple_shift_eq_nextOddTriple index

omit [CompleteSpace E] [Nonempty M] in
theorem oddTriple_initial_eq_orbit
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (index : Fin (pairCount + 1)) :
    globalGeodesicOrbit (I := I) (M := M)
        (data.oddTriple 0).initial (index : ℝ) =
      (data.oddTriple index).initial := by
  induction index using Fin.induction with
  | zero =>
      simpa using
        (globalGeodesicOrbit_initial
          (I := I) (M := M) (data.oddTriple 0).initial)
  | succ index induction =>
      have hinduction :
          globalGeodesicOrbit (I := I) (M := M)
              (data.oddTriple 0).initial (index : ℝ) =
            (data.oddTriple index.castSucc).initial := by
        simpa using induction
      calc
        globalGeodesicOrbit (I := I) (M := M)
            (data.oddTriple 0).initial (index.succ : ℝ) =
            globalGeodesicOrbit (I := I) (M := M)
              (data.oddTriple 0).initial ((index : ℝ) + 1) := by
                congr 1
                norm_num
        _ =
            globalGeodesicOrbit (I := I) (M := M)
              (globalGeodesicOrbit (I := I) (M := M)
                (data.oddTriple 0).initial (index : ℝ)) 1 := by
                  simpa only [add_comm] using
                    (globalGeodesicOrbit_add
                      (I := I) (M := M)
                      (data.oddTriple 0).initial (index : ℝ) 1).symm
        _ =
            globalGeodesicOrbit (I := I) (M := M)
              (data.oddTriple index.castSucc).initial 1 := by
                rw [hinduction]
        _ = (data.oddTriple index.succ).initial :=
          data.oddTriple_step index

noncomputable def period
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (_data :
      EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal) : ℝ :=
  (pairCount : ℝ) + 1

noncomputable def loopLength
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal) : ℝ :=
  data.period * (2 * data.edgeLength)

omit [CompleteSpace E] [Nonempty M] in
theorem initial_base_eq
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal) :
    (data.oddTriple 0).initial.1 = base := by
  calc
    (data.oddTriple 0).initial.1 = data.replaced.1 0 :=
      (data.oddTriple 0).base_eq
    _ = data.vertices.1 0 := rfl
    _ = base := data.based.1

omit [CompleteSpace E] [Nonempty M] in
theorem orbit_period_eq_base
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal) :
    (globalGeodesicOrbit (I := I) (M := M)
      (data.oddTriple 0).initial data.period).1 = base := by
  have hlastState :
      globalGeodesicOrbit (I := I) (M := M)
          (data.oddTriple 0).initial (pairCount : ℝ) =
        (data.oddTriple (Fin.last pairCount)).initial := by
    simpa using data.oddTriple_initial_eq_orbit (Fin.last pairCount)
  have hlastIndex :
      (Fin.last pairCount).succ = Fin.last (pairCount + 1) :=
    Fin.ext rfl
  calc
    (globalGeodesicOrbit (I := I) (M := M)
        (data.oddTriple 0).initial data.period).1 =
        (globalGeodesicOrbit (I := I) (M := M)
          (data.oddTriple 0).initial ((pairCount : ℝ) + 1)).1 := rfl
    _ =
        (globalGeodesicOrbit (I := I) (M := M)
          (globalGeodesicOrbit (I := I) (M := M)
            (data.oddTriple 0).initial (pairCount : ℝ)) 1).1 := by
              simpa only [add_comm] using
                congrArg Bundle.TotalSpace.proj
                  (globalGeodesicOrbit_add
                    (I := I) (M := M)
                    (data.oddTriple 0).initial (pairCount : ℝ) 1).symm
    _ =
        (globalGeodesicOrbit (I := I) (M := M)
          (data.oddTriple (Fin.last pairCount)).initial 1).1 := by
            rw [hlastState]
    _ = data.replaced.1 (Fin.last pairCount).succ :=
      (data.oddTriple (Fin.last pairCount)).endpoint_eq
    _ = data.vertices.1 (Fin.last (pairCount + 1)) := by
      rw [hlastIndex]
      rfl
    _ = base := data.based.2

omit [CompleteSpace E] [Nonempty M] in
theorem isClosedGeodesicLoop
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal) :
    IsClosedGeodesicLoop
      (I := I) (M := M)
      (geodesic (I := I) (M := M)
        (data.oddTriple 0).initial.1 (data.oddTriple 0).initial.2)
      data.period data.loopLength := by
  let initial := (data.oddTriple 0).initial
  have hperiod : 0 < data.period := by
    unfold period
    positivity
  have hnorm :
      ‖initial.2‖ = 2 * data.edgeLength :=
    (data.oddTriple 0).norm_eq
  have hlength : 0 < data.loopLength := by
    unfold loopLength
    exact mul_pos hperiod (mul_pos (by norm_num) data.edgeLength_pos)
  refine ⟨⟨initial.1, initial.2, rfl⟩, hperiod, hlength, ?_, ?_⟩
  · rw [geodesic_initial]
    change initial.1 =
      (globalGeodesicOrbit (I := I) (M := M) initial data.period).1
    rw [data.initial_base_eq, data.orbit_period_eq_base]
  · rw [FillingSampling.geodesic_pathELength_zero_eq_mul_norm
      (I := I) (M := M) initial.1 initial.2 hperiod.le]
    unfold loopLength
    rw [hnorm]

omit [CompleteSpace E] [Nonempty M] in
theorem loopLength_sq_div_two_eq_energy
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal) :
    data.loopLength ^ 2 / 2 =
      GlobalEnergyReplacement.vertexDataEnergy data.vertices := by
  have hreplaced :=
    GlobalEnergyReplacement.IsEnergyCycleCritical.replaceOdd_energy_eq
      radius edgeBound hradius hglobal data.two_edgeBound_le
        data.fine data.critical
  rw [← hreplaced]
  unfold loopLength period
  unfold GlobalEnergyReplacement.vertexDataEnergy
    GlobalEnergyReplacement.vertexDataSquaredLength
  simp_rw [
    GlobalEnergyReplacement.IsEnergyCycleCritical.replaced_left_edge_eq_first
      radius edgeBound hradius hglobal data.two_edgeBound_le
        data.fine data.critical,
    GlobalEnergyReplacement.IsEnergyCycleCritical.replaced_right_edge_eq_first
      radius edgeBound hradius hglobal data.two_edgeBound_le
        data.fine data.critical]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  dsimp only [edgeLength, replaced]
  push_cast
  ring

omit [CompleteSpace E] [Nonempty M] in
theorem pi_le_loopLength_of_energy
    {base : M} {pairCount : ℕ}
    {radius edgeBound : ℝ} {hradius : 0 < radius}
    {hglobal : radius < globalInjectivityRadius (I := I) (M := M)}
    (data :
      EnergyCriticalOrbitData
        (I := I) base pairCount radius edgeBound hradius hglobal)
    (henergy :
      Real.pi ^ 2 / 2 ≤
        GlobalEnergyReplacement.vertexDataEnergy data.vertices) :
    Real.pi ≤ data.loopLength := by
  rw [← data.loopLength_sq_div_two_eq_energy] at henergy
  have hlength : 0 < data.loopLength := by
    unfold loopLength period
    exact mul_pos (by positivity)
      (mul_pos (by norm_num) data.edgeLength_pos)
  nlinarith [Real.pi_pos]

omit [Nonempty M] in
theorem exists_energyCriticalOrbitData_of_closedGeodesicLoop
    [SimplyConnectedSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {curve : ℝ → M} {sourcePeriod sourceLength : ℝ}
    (hloop :
      IsClosedGeodesicLoop
        (I := I) (M := M) curve sourcePeriod sourceLength)
    (radius : ℝ) (hradius : 0 < radius)
    (hglobal : radius < globalInjectivityRadius (I := I) (M := M)) :
    ∃ (pairCount : ℕ)
        (data :
          EnergyCriticalOrbitData
            (I := I) (curve 0) pairCount radius (radius / 4)
              hradius hglobal),
      Real.pi ≤ data.loopLength := by
  obtain ⟨pairCount, vertices, hvertices, hcritical, henergy⟩ :=
    exists_energyCritical_pi_sq_div_two_le_of_closedGeodesicLoop
      (I := I) (M := M) cov htor hmet hpinch hloop
        radius hradius hglobal
  have henergyPos :
      0 < GlobalEnergyReplacement.vertexDataEnergy vertices := by
    nlinarith [Real.pi_pos]
  let data :
      EnergyCriticalOrbitData
        (I := I) (curve 0) pairCount radius (radius / 4)
          hradius hglobal := {
    vertices := vertices
    based := hvertices.1
    fine := hvertices.2
    two_edgeBound_le := by linarith
    critical := hcritical
    energy_pos := henergyPos }
  exact ⟨pairCount, data, data.pi_le_loopLength_of_energy henergy⟩

end EnergyCriticalOrbitData

end FillingSampling

end PolygonHomotopy

end Submission.SphereTheorem
