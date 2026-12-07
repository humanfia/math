import Submission.SphereTheorem.Final

open LeanEval.Geometry.SphereTheorem
open scoped Manifold ContDiff Bundle Topology
open Bundle ContDiff Set VectorField CovariantDerivative Metric Filter

namespace Submission.SphereTheorem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]

noncomputable def lowerCurvatureLocalRadius (curvature : ℝ) : ℝ :=
  min (Real.pi / 12) (Real.pi / 12 / Real.sqrt curvature)

theorem lowerCurvatureLocalRadius_pos
    {curvature : ℝ} (hcurvature : 0 < curvature) :
    0 < lowerCurvatureLocalRadius curvature := by
  unfold lowerCurvatureLocalRadius
  exact lt_min (by positivity) (by positivity)

theorem three_mul_lowerCurvatureLocalRadius_lt_pi_div_two
    (curvature : ℝ) :
    3 * lowerCurvatureLocalRadius curvature < Real.pi / 2 := by
  unfold lowerCurvatureLocalRadius
  calc
    3 * min (Real.pi / 12) (Real.pi / 12 / Real.sqrt curvature) ≤
        3 * (Real.pi / 12) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    _ < Real.pi / 2 := by nlinarith [Real.pi_pos]

theorem three_mul_lowerCurvatureLocalRadius_lt_modelDiameter
    {curvature : ℝ} (hcurvature : 0 < curvature) :
    3 * lowerCurvatureLocalRadius curvature <
      Real.pi / Real.sqrt curvature := by
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  unfold lowerCurvatureLocalRadius
  calc
    3 * min (Real.pi / 12) (Real.pi / 12 / Real.sqrt curvature) ≤
        3 * (Real.pi / 12 / Real.sqrt curvature) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    _ = (3 * (Real.pi / 12)) / Real.sqrt curvature := by ring
    _ < Real.pi / Real.sqrt curvature :=
      (div_lt_div_iff_of_pos_right hsqrt).2 (by nlinarith [Real.pi_pos])

theorem lowerCurvatureLocalRadius_lt_northern
    {curvature : ℝ} (hcurvature : 0 < curvature) :
    lowerCurvatureLocalRadius curvature <
      Real.pi / 2 / Real.sqrt curvature := by
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  unfold lowerCurvatureLocalRadius
  calc
    min (Real.pi / 12) (Real.pi / 12 / Real.sqrt curvature) ≤
        Real.pi / 12 / Real.sqrt curvature := min_le_right _ _
    _ < Real.pi / 2 / Real.sqrt curvature :=
      (div_lt_div_iff_of_pos_right hsqrt).2 (by nlinarith [Real.pi_pos])

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem sphericalInterpolationRadius_le_two_mul_add
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature firstRadius lastRadius angle time : ℝ}
    (hcurvature : 0 < curvature)
    (first last : V) (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hfirstNonnegative : 0 ≤ firstRadius)
    (hlastNonnegative : 0 ≤ lastRadius)
    (hfirstBound : firstRadius ≤ Real.pi / Real.sqrt curvature)
    (hlastBound : lastRadius ≤ Real.pi / Real.sqrt curvature)
    (hanglePositive : 0 < angle) (hanglePi : angle < Real.pi)
    (hangle : angle =
      modelHingeAngle curvature firstRadius lastRadius first last)
    (htime : time ∈ Icc (0 : ℝ) angle) :
    sphericalInterpolationRadius curvature
        (modelPolarPoint curvature firstRadius first)
        (modelPolarPoint curvature lastRadius last) angle time ≤
      2 * firstRadius + lastRadius := by
  let firstPoint := modelPolarPoint curvature firstRadius first
  let lastPoint := modelPolarPoint curvature lastRadius last
  let pathPoint := sphericalInterpolation firstPoint lastPoint angle time
  let north := modelPolarPoint curvature 0 first
  have hfirstPointNorm : ‖firstPoint‖ = 1 :=
    modelPolarPoint_norm curvature firstRadius first hfirstUnit
  have hlastPointNorm : ‖lastPoint‖ = 1 :=
    modelPolarPoint_norm curvature lastRadius last hlastUnit
  have hnorthNorm : ‖north‖ = 1 :=
    modelPolarPoint_norm curvature 0 first hfirstUnit
  have hinner : inner ℝ firstPoint lastPoint = Real.cos angle := by
    rw [hangle]
    symm
    exact cos_modelHingeAngle curvature firstRadius lastRadius first last
      hfirstUnit hlastUnit
  have hpathNorm : ‖pathPoint‖ = 1 :=
    sphericalInterpolation_norm firstPoint lastPoint hanglePositive hanglePi
      hfirstPointNorm hlastPointNorm hinner time
  have hnorthInner :
      inner ℝ north pathPoint =
        sphericalInterpolationHeight firstPoint lastPoint angle time := by
    simp only [north, modelPolarPoint, WithLp.prod_inner_apply,
      RCLike.inner_apply, conj_trivial, Real.cos_zero, Real.sin_zero,
      zero_smul, inner_zero_left, mul_zero, add_zero, mul_one]
    change (sphericalInterpolation firstPoint lastPoint angle time).fst =
      sphericalInterpolationHeight firstPoint lastPoint angle time
    exact sphericalInterpolation_fst firstPoint lastPoint angle time
  have hnorthPath :
      modelSphereDistance curvature north pathPoint =
        sphericalInterpolationRadius curvature firstPoint lastPoint angle time := by
    unfold modelSphereDistance sphericalInterpolationRadius
    rw [hnorthInner]
  have hnorthFirst :
      modelSphereDistance curvature north firstPoint = firstRadius := by
    change modelHingeDistance curvature 0 firstRadius first first = firstRadius
    exact modelHingeDistance_zero_left first first hcurvature hfirstUnit
      hfirstNonnegative hfirstBound
  have hfirstPath :
      modelSphereDistance curvature firstPoint pathPoint =
        time / Real.sqrt curvature := by
    have hsin : Real.sin angle ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hanglePositive hanglePi).ne'
    calc
      modelSphereDistance curvature firstPoint pathPoint =
          modelSphereDistance curvature
            (sphericalInterpolation firstPoint lastPoint angle 0)
            (sphericalInterpolation firstPoint lastPoint angle time) := by
        rw [sphericalInterpolation_zero firstPoint lastPoint hsin]
      _ = (time - 0) / Real.sqrt curvature :=
        modelSphereDistance_sphericalInterpolation curvature
          firstPoint lastPoint hanglePositive hanglePi hfirstPointNorm
          hlastPointNorm hinner (firstTime := 0) (lastTime := time)
          (by simpa using htime.1) (by linarith [htime.2, hanglePi])
      _ = time / Real.sqrt curvature := by rw [sub_zero]
  have hfirstLast :
      modelSphereDistance curvature firstPoint lastPoint ≤
        firstRadius + lastRadius := by
    have hfirstNorth :
        modelSphereDistance curvature firstPoint north = firstRadius := by
      simpa only [modelSphereDistance, real_inner_comm] using hnorthFirst
    have hnorthLast :
        modelSphereDistance curvature north lastPoint = lastRadius := by
      change modelHingeDistance curvature 0 lastRadius first last = lastRadius
      exact modelHingeDistance_zero_left first last hcurvature hlastUnit
        hlastNonnegative hlastBound
    calc
      modelSphereDistance curvature firstPoint lastPoint ≤
          modelSphereDistance curvature firstPoint north +
            modelSphereDistance curvature north lastPoint :=
        modelSphereDistance_triangle hcurvature firstPoint north lastPoint
          hfirstPointNorm hnorthNorm hlastPointNorm
      _ = firstRadius + lastRadius := by rw [hfirstNorth, hnorthLast]
  have htimeDistance :
      time / Real.sqrt curvature ≤
        modelSphereDistance curvature firstPoint lastPoint := by
    calc
      time / Real.sqrt curvature ≤ angle / Real.sqrt curvature :=
        div_le_div_of_nonneg_right htime.2 (Real.sqrt_nonneg curvature)
      _ = modelSphereDistance curvature firstPoint lastPoint := by
        rw [hangle]
        rfl
  calc
    sphericalInterpolationRadius curvature firstPoint lastPoint angle time =
        modelSphereDistance curvature north pathPoint := hnorthPath.symm
    _ ≤ modelSphereDistance curvature north firstPoint +
          modelSphereDistance curvature firstPoint pathPoint :=
      modelSphereDistance_triangle hcurvature north firstPoint pathPoint
        hnorthNorm hfirstPointNorm hpathNorm
    _ = firstRadius + time / Real.sqrt curvature := by
      rw [hnorthFirst, hfirstPath]
    _ ≤ firstRadius +
        modelSphereDistance curvature firstPoint lastPoint :=
      add_le_add le_rfl htimeDistance
    _ ≤ firstRadius + (firstRadius + lastRadius) :=
      add_le_add le_rfl hfirstLast
    _ = 2 * firstRadius + lastRadius := by ring

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem modelHingeDistance_le_of_directionAngle_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature firstRadius lastRadius : ℝ}
    (hcurvature : 0 < curvature)
    (hfirstRadius : 0 < firstRadius) (hlastRadius : 0 < lastRadius)
    (hfirstBound : firstRadius < Real.pi / Real.sqrt curvature)
    (hlastBound : lastRadius < Real.pi / Real.sqrt curvature)
    (first firstLast second secondLast : V)
    (hfirstUnit : ‖first‖ = 1) (hfirstLastUnit : ‖firstLast‖ = 1)
    (hsecondUnit : ‖second‖ = 1) (hsecondLastUnit : ‖secondLast‖ = 1)
    (hangle : InnerProductGeometry.angle first firstLast ≤
      InnerProductGeometry.angle second secondLast) :
    modelHingeDistance curvature firstRadius lastRadius first firstLast ≤
      modelHingeDistance curvature firstRadius lastRadius second secondLast := by
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hfirstAnglePositive :
      0 < Real.sqrt curvature * firstRadius := mul_pos hsqrt hfirstRadius
  have hlastAnglePositive :
      0 < Real.sqrt curvature * lastRadius := mul_pos hsqrt hlastRadius
  have hfirstAnglePi :
      Real.sqrt curvature * firstRadius < Real.pi := by
    simpa only [mul_comm] using (lt_div_iff₀ hsqrt).mp hfirstBound
  have hlastAnglePi :
      Real.sqrt curvature * lastRadius < Real.pi := by
    simpa only [mul_comm] using (lt_div_iff₀ hsqrt).mp hlastBound
  have hfirstSin :
      0 < Real.sin (Real.sqrt curvature * firstRadius) :=
    Real.sin_pos_of_pos_of_lt_pi hfirstAnglePositive hfirstAnglePi
  have hlastSin :
      0 < Real.sin (Real.sqrt curvature * lastRadius) :=
    Real.sin_pos_of_pos_of_lt_pi hlastAnglePositive hlastAnglePi
  have hdirectionInner :
      inner ℝ second secondLast ≤ inner ℝ first firstLast := by
    rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
        hsecondUnit hsecondLastUnit,
      InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
        hfirstUnit hfirstLastUnit]
    exact Real.cos_le_cos_of_nonneg_of_le_pi
      (InnerProductGeometry.angle_nonneg first firstLast)
      (InnerProductGeometry.angle_le_pi second secondLast) hangle
  have hpolarInner :
      inner ℝ
          (modelPolarPoint curvature firstRadius second)
          (modelPolarPoint curvature lastRadius secondLast) ≤
        inner ℝ
          (modelPolarPoint curvature firstRadius first)
          (modelPolarPoint curvature lastRadius firstLast) := by
    rw [modelPolarPoint_inner, modelPolarPoint_inner]
    nlinarith [mul_pos hfirstSin hlastSin]
  unfold modelHingeDistance modelHingeAngle
  exact div_le_div_of_nonneg_right
    (Real.arccos_le_arccos hpolarInner) hsqrt.le

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem modelHingeDistance_continuousAt_curvature
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (firstRadius lastRadius : ℝ) (first last : V) :
    ContinuousAt (fun current =>
      modelHingeDistance current firstRadius lastRadius first last)
      curvature := by
  unfold modelHingeDistance modelHingeAngle
  simp only [modelPolarPoint_inner]
  have hsqrt : ContinuousAt (fun current : ℝ => Real.sqrt current) curvature :=
    Real.continuous_sqrt.continuousAt
  have hfirstAngle :
      ContinuousAt (fun current : ℝ =>
        Real.sqrt current * firstRadius) curvature :=
    hsqrt.mul continuousAt_const
  have hlastAngle :
      ContinuousAt (fun current : ℝ =>
        Real.sqrt current * lastRadius) curvature :=
    hsqrt.mul continuousAt_const
  have hinner :
      ContinuousAt (fun current : ℝ =>
        Real.cos (Real.sqrt current * firstRadius) *
            Real.cos (Real.sqrt current * lastRadius) +
          Real.sin (Real.sqrt current * firstRadius) *
            Real.sin (Real.sqrt current * lastRadius) *
              inner ℝ first last) curvature :=
    ((Real.continuous_cos.continuousAt.comp hfirstAngle).mul
      (Real.continuous_cos.continuousAt.comp hlastAngle)).add
      (((Real.continuous_sin.continuousAt.comp hfirstAngle).mul
        (Real.continuous_sin.continuousAt.comp hlastAngle)).mul
          continuousAt_const)
  exact hinner.arccos.div hsqrt (Real.sqrt_pos.2 hcurvature).ne'

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem modelHingeDistance_complementRadius_eq_modelDiameter_of_perimeter_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature firstRadius lastRadius opposite : ℝ}
    (hcurvature : 0 < curvature)
    (first last : V) (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hfirstPositive : 0 < firstRadius)
    (hlastPositive : 0 < lastRadius)
    (hfirstBound : firstRadius < Real.pi / Real.sqrt curvature)
    (hlastBound : lastRadius < Real.pi / Real.sqrt curvature)
    (hperimeter : firstRadius + lastRadius + opposite =
      2 * (Real.pi / Real.sqrt curvature))
    (hexact : modelHingeDistance curvature firstRadius lastRadius first last =
      opposite) :
    modelHingeDistance curvature
        (Real.pi / Real.sqrt curvature - lastRadius) lastRadius first last =
      Real.pi / Real.sqrt curvature := by
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hsqrtNe : Real.sqrt curvature ≠ 0 := hsqrt.ne'
  have hfirstAnglePositive :
      0 < Real.sqrt curvature * firstRadius :=
    mul_pos hsqrt hfirstPositive
  have hlastAnglePositive :
      0 < Real.sqrt curvature * lastRadius :=
    mul_pos hsqrt hlastPositive
  have hfirstAnglePi :
      Real.sqrt curvature * firstRadius < Real.pi := by
    simpa only [mul_comm] using (lt_div_iff₀ hsqrt).mp hfirstBound
  have hlastAnglePi :
      Real.sqrt curvature * lastRadius < Real.pi := by
    simpa only [mul_comm] using (lt_div_iff₀ hsqrt).mp hlastBound
  have hfirstSin :
      0 < Real.sin (Real.sqrt curvature * firstRadius) :=
    Real.sin_pos_of_pos_of_lt_pi hfirstAnglePositive hfirstAnglePi
  have hlastSin :
      0 < Real.sin (Real.sqrt curvature * lastRadius) :=
    Real.sin_pos_of_pos_of_lt_pi hlastAnglePositive hlastAnglePi
  have hangle :
      modelHingeAngle curvature firstRadius lastRadius first last =
        Real.sqrt curvature * opposite := by
    calc
      modelHingeAngle curvature firstRadius lastRadius first last =
          modelHingeDistance curvature firstRadius lastRadius first last *
            Real.sqrt curvature := by
        unfold modelHingeDistance
        field_simp
      _ = opposite * Real.sqrt curvature := by rw [hexact]
      _ = Real.sqrt curvature * opposite := mul_comm _ _
  have hoppositeAngle :
      Real.sqrt curvature * opposite =
        2 * Real.pi -
          (Real.sqrt curvature * firstRadius +
            Real.sqrt curvature * lastRadius) := by
    rw [show opposite =
      2 * (Real.pi / Real.sqrt curvature) - firstRadius - lastRadius by
        linarith]
    field_simp
    ring
  have hcos := congrArg Real.cos hangle
  rw [cos_modelHingeAngle curvature firstRadius lastRadius first last
      hfirstUnit hlastUnit,
    hoppositeAngle, Real.cos_two_pi_sub, Real.cos_add,
    modelPolarPoint_inner] at hcos
  have hinner : inner ℝ first last = -1 := by
    nlinarith [mul_pos hfirstSin hlastSin]
  have hfirstNegLast : first = -last :=
    (inner_eq_neg_one_iff_of_norm_eq_one hfirstUnit hlastUnit).1 hinner
  have hlastNegFirst : last = -first := by
    simpa using (congrArg Neg.neg hfirstNegLast).symm
  rw [hlastNegFirst]
  calc
    modelHingeDistance curvature
        (Real.pi / Real.sqrt curvature - lastRadius) lastRadius first (-first) =
      (Real.pi / Real.sqrt curvature - lastRadius) + lastRadius :=
        modelHingeDistance_antipodal first hcurvature hfirstUnit
          (sub_nonneg.mpr hlastBound.le) hlastPositive.le (by
            ring_nf
            exact le_rfl)
    _ = Real.pi / Real.sqrt curvature := by ring

set_option maxHeartbeats 3000000 in
omit [Nonempty M] [IsRiemannianManifold I M] in
theorem localWeakHingeJacobiInequality_of_lowerCurvature
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    {source first last : ℝ} (hsourceFirst : source < first)
    (hfirstLast : first ≤ last)
    (hlast : last < source + Real.pi / 2)
    (hwindow : last - source < Real.pi / Real.sqrt curvature)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hvelocityParallel : IsParallelAlong (I := I) (M := M) curve
      (curveVelocity (I := I) curve))
    (hvelocityUnit : ∀ time, ‖curveVelocity (I := I) curve time‖ = 1)
    (hjacobi : IsJacobiField (I := I) (M := M) cov htor curve jacobi)
    (hsourceZero : jacobi source = 0)
    (hnormal : ∀ time ∈ Icc source last,
      inner ℝ (jacobi time) (curveVelocity (I := I) curve time) = 0) :
    sn curvature (first - source) * ‖jacobi last‖ ≤
      sn curvature (last - source) * ‖jacobi first‖ := by
  have hfinrank : 0 < Module.finrank ℝ E := by omega
  let times := Ioo source (source + Real.pi / 2)
  have htimesOpen : IsOpen times := isOpen_Ioo
  have hnoConjugate : HasNoConjugateTimesOn
      (I := I) (M := M) cov htor curve source times :=
    hasNoConjugateTimesOn_Ioo_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch curve source hgeodesic
        hcurve hposition hvelocityParallel hvelocityUnit
  apply lowerRauch_norm_le_of_geometric
    (I := I) (M := M) cov htor hmet curve jacobi hcurvature
      hsourceFirst hfirstLast hwindow hsectional
      hgeodesic hcurve hposition hvelocityParallel
      (fun time _ => hvelocityUnit time) hjacobi hsourceZero hnormal
      hfinrank times htimesOpen hnoConjugate
  intro time htime
  exact ⟨htime.1, htime.2.trans_lt hlast⟩

set_option maxHeartbeats 3000000 in
omit [Nonempty M] [IsRiemannianManifold I M] in
theorem localWeakRadialGeodesicTangentInequality_of_lowerCurvature
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (p : M) (tangent direction : TangentSpace I p)
    (htangentUnit : ‖tangent‖ = 1)
    (horthogonal : inner ℝ direction tangent = 0)
    {first last : ℝ} (hfirst : 0 < first) (hfirstLast : first ≤ last)
    (hlast : last < Real.pi / 2)
    (hwindow : last < Real.pi / Real.sqrt curvature) :
    sn curvature first *
        ‖geodesicTimeTangentMap (I := I) (M := M)
          p tangent last direction‖ ≤
      sn curvature last *
        ‖geodesicTimeTangentMap (I := I) (M := M)
          p tangent first direction‖ := by
  let curve := geodesic (I := I) (M := M) p tangent
  let jacobi := geodesicVelocityVariation
    (I := I) (M := M) p tangent direction
  have hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve :=
    ⟨p, tangent, rfl⟩
  have hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) p tangent
  have hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time :=
    geodesic_curveCoordinate_contDiffAt_two (I := I) (M := M) p tangent
  have hparallel : IsParallelAlong (I := I) (M := M) curve
      (curveVelocity (I := I) curve) :=
    geodesic_curveVelocity_isParallelAlong (I := I) (M := M) p tangent
  have hvelocityUnit : ∀ time,
      ‖curveVelocity (I := I) curve time‖ = 1 := by
    intro time
    rw [show curve = geodesic (I := I) (M := M) p tangent from rfl,
      geodesic_curveVelocity_norm_eq_initial, htangentUnit]
  have hjacobi : IsJacobiField (I := I) (M := M) cov htor curve jacobi :=
    geodesicVelocityVariation_isJacobiField
      (I := I) (M := M) cov htor hmet p tangent direction
  have hsourceZero : jacobi 0 = 0 :=
    geodesicVelocityVariation_zero (I := I) (M := M) p tangent direction
  have hnormal : ∀ time ∈ Icc (0 : ℝ) last,
      inner ℝ (jacobi time) (curveVelocity (I := I) curve time) = 0 :=
    geodesicVelocityVariation_normal_of_inner_eq_zero
      (I := I) (M := M) cov htor hmet p tangent direction horthogonal last
  have hcomparison := localWeakHingeJacobiInequality_of_lowerCurvature
    (I := I) (M := M) hdim cov htor hmet hpinch hcurvature hsectional
      curve jacobi hfirst hfirstLast (by simpa using hlast)
      (by simpa using hwindow) hgeodesic hcurve hposition hparallel
      hvelocityUnit hjacobi hsourceZero hnormal
  simpa only [sub_zero, jacobi, geodesicVelocityVariation] using hcomparison

set_option maxHeartbeats 4000000 in
omit [Nonempty M] [IsRiemannianManifold I M] in
theorem localWeakRadialGeodesicTangent_le_model_of_lowerCurvature
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (p : M) (tangent direction : TangentSpace I p)
    (htangentUnit : ‖tangent‖ = 1)
    (horthogonal : inner ℝ direction tangent = 0)
    {last : ℝ} (hlastNonnegative : 0 ≤ last)
    (hlast : last < Real.pi / 2)
    (hwindow : last < Real.pi / Real.sqrt curvature) :
    ‖geodesicTimeTangentMap (I := I) (M := M)
        p tangent last direction‖ ≤
      sn curvature last * ‖direction‖ := by
  rcases hlastNonnegative.eq_or_lt with rfl | hlastPositive
  · change ‖geodesicVelocityVariation
      (I := I) (M := M) p tangent direction 0‖ ≤ _
    simp
  let field := geodesicVelocityVariation
    (I := I) (M := M) p tangent direction
  let endpointNorm := ‖geodesicTimeTangentMap
    (I := I) (M := M) p tangent last direction‖
  have hsnLimit : Tendsto (fun first => sn curvature first / first)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hlimit := (hasDerivAt_sn hcurvature 0).tendsto_slope_zero_right
    simpa only [zero_add, sn_zero, sub_zero, smul_eq_mul, inv_mul_eq_div,
      mul_zero, Real.cos_zero] using hlimit
  have hfieldLimit : Tendsto (fun first => ‖field first‖ / first)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖direction‖) :=
    geodesicVelocityVariation_norm_div_tendsto_zero_right
      (I := I) (M := M) cov htor hmet p tangent direction
  have hleftLimit : Tendsto
      (fun first => (sn curvature first / first) * endpointNorm)
      (𝓝[>] (0 : ℝ)) (𝓝 endpointNorm) := by
    simpa using hsnLimit.mul_const endpointNorm
  have hrightLimit : Tendsto
      (fun first => sn curvature last * (‖field first‖ / first))
      (𝓝[>] (0 : ℝ)) (𝓝 (sn curvature last * ‖direction‖)) :=
    hfieldLimit.const_mul (sn curvature last)
  have hcomparison : ∀ᶠ first in 𝓝[>] (0 : ℝ),
      (sn curvature first / first) * endpointNorm ≤
        sn curvature last * (‖field first‖ / first) := by
    have hlt : ∀ᶠ first in 𝓝 (0 : ℝ), first < last :=
      eventually_lt_nhds hlastPositive
    filter_upwards [eventually_mem_nhdsWithin, hlt.filter_mono inf_le_left]
      with first hfirstPositive hfirstLast
    have hraw :=
      localWeakRadialGeodesicTangentInequality_of_lowerCurvature
        (I := I) (M := M) hdim cov htor hmet hpinch hcurvature
          hsectional p tangent direction htangentUnit horthogonal
          hfirstPositive hfirstLast.le hlast hwindow
    change sn curvature first * endpointNorm ≤
      sn curvature last * ‖field first‖ at hraw
    calc
      (sn curvature first / first) * endpointNorm =
          (sn curvature first * endpointNorm) / first := by ring
      _ ≤ (sn curvature last * ‖field first‖) / first :=
        (div_le_div_iff_of_pos_right hfirstPositive).2 hraw
      _ = sn curvature last * (‖field first‖ / first) := by ring
  exact le_of_tendsto_of_tendsto hleftLimit hrightLimit hcomparison

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
omit [Nonempty M] [IsRiemannianManifold I M] in
theorem expMapTangentMap_polar_norm_le_model_of_lowerCurvature
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (p : M) (tangent angularDirection : TangentSpace I p)
    (radialRate radius : ℝ)
    (htangentUnit : ‖tangent‖ = 1)
    (horthogonal : inner ℝ angularDirection tangent = 0)
    (hradiusPositive : 0 < radius)
    (hradius : radius < Real.pi / 2)
    (hwindow : radius < Real.pi / Real.sqrt curvature) :
    ‖expMapTangentMap (I := I) (M := M) p (radius • tangent)
        (radialRate • tangent + radius • angularDirection)‖ ≤
      Real.sqrt (radialRate ^ 2 +
        (sn curvature radius * ‖angularDirection‖) ^ 2) := by
  rw [expMap_smul (I := I) (M := M) p tangent radius]
  let radialVelocity := curveVelocity (I := I)
    (geodesic (I := I) (M := M) p tangent) radius
  let angularVelocity := geodesicTimeTangentMap
    (I := I) (M := M) p tangent radius angularDirection
  have hdecompose :
      expMapTangentMap (I := I) (M := M) p (radius • tangent)
          (radialRate • tangent + radius • angularDirection) =
        radialRate • radialVelocity + angularVelocity := by
    calc
      expMapTangentMap (I := I) (M := M) p (radius • tangent)
          (radialRate • tangent + radius • angularDirection) =
          expMapTangentMap (I := I) (M := M) p (radius • tangent)
              (radialRate • tangent) +
            expMapTangentMap (I := I) (M := M) p (radius • tangent)
              (radius • angularDirection) := map_add _ _ _
      _ = radialRate •
            expMapTangentMap (I := I) (M := M) p
              (radius • tangent) tangent +
          expMapTangentMap (I := I) (M := M) p
            (radius • tangent) (radius • angularDirection) := by
        rw [map_smul]
      _ = radialRate • radialVelocity + angularVelocity := by
        rw [expMapTangentMap_radial_of_ne_zero
          (I := I) (M := M) cov htor hmet p tangent hradiusPositive.ne',
          ← geodesicTimeTangentMap_eq_expMapTangentMap_smul]
  have hangularNorm : ‖angularVelocity‖ ≤
      sn curvature radius * ‖angularDirection‖ :=
    localWeakRadialGeodesicTangent_le_model_of_lowerCurvature
      (I := I) (M := M) hdim cov htor hmet hpinch hcurvature
        hsectional p tangent angularDirection htangentUnit horthogonal
        hradiusPositive.le hradius hwindow
  have hradialNorm : ‖radialVelocity‖ = 1 :=
    (geodesic_curveVelocity_norm_eq_initial
      (I := I) (M := M) p tangent radius).trans htangentUnit
  have hangularOrthogonal : inner ℝ angularVelocity radialVelocity = 0 := by
    change inner ℝ
        (geodesicVelocityVariation
          (I := I) (M := M) p tangent angularDirection radius)
        (curveVelocity (I := I)
          (geodesic (I := I) (M := M) p tangent) radius) = 0
    rw [inner_geodesicVelocityVariation_curveVelocity
      (I := I) (M := M) cov htor hmet p tangent angularDirection radius
        hradiusPositive.le, horthogonal, mul_zero]
  have hradialAngularOrthogonal :
      inner ℝ radialVelocity angularVelocity = 0 := by
    rw [real_inner_comm, hangularOrthogonal]
  have hnormSq : ‖radialRate • radialVelocity + angularVelocity‖ ^ 2 =
      radialRate ^ 2 + ‖angularVelocity‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, hradialAngularOrthogonal,
      mul_zero, mul_zero, norm_smul, hradialNorm, mul_one, Real.norm_eq_abs,
      sq_abs, add_zero]
  have hmodelNonnegative :
      0 ≤ sn curvature radius * ‖angularDirection‖ :=
    mul_nonneg (sn_pos hcurvature hradiusPositive hwindow).le (norm_nonneg _)
  have hangularSquare : ‖angularVelocity‖ ^ 2 ≤
      (sn curvature radius * ‖angularDirection‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hmodelNonnegative).2 hangularNorm
  let geodesicNorm : Norm (TangentSpace I
      (geodesic (I := I) (M := M) p tangent radius)) := inferInstance
  have hnormDecompose :
      (@norm _ geodesicNorm
        (expMapTangentMap (I := I) (M := M) p (radius • tangent)
          (radialRate • tangent + radius • angularDirection))) ^ 2 =
        ‖radialRate • radialVelocity + angularVelocity‖ ^ 2 :=
    congrArg (fun value => (@norm _ geodesicNorm value) ^ 2) hdecompose
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt]
  · calc
      _ = ‖radialRate • radialVelocity + angularVelocity‖ ^ 2 :=
        hnormDecompose
      _ = radialRate ^ 2 + ‖angularVelocity‖ ^ 2 := hnormSq
      _ ≤ radialRate ^ 2 +
          (sn curvature radius * ‖angularDirection‖) ^ 2 :=
        add_le_add le_rfl hangularSquare
  · positivity

set_option maxHeartbeats 4000000 in
omit [Nonempty M] [IsRiemannianManifold I M] in
theorem mfderiv_expMap_polarPath_norm_le_model_of_lowerCurvature
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (p : M) (radiusPath : ℝ → ℝ)
    (directionPath : ℝ → TangentSpace I p)
    (parameter radialRate : ℝ) (angularDirection : TangentSpace I p)
    (hradiusDerivative : HasDerivAt radiusPath radialRate parameter)
    (hdirectionDerivative : HasDerivAt directionPath angularDirection parameter)
    (hdirectionUnit : ‖directionPath parameter‖ = 1)
    (horthogonal : inner ℝ angularDirection (directionPath parameter) = 0)
    (hradiusPositive : 0 < radiusPath parameter)
    (hradius : radiusPath parameter < Real.pi / 2)
    (hwindow : radiusPath parameter < Real.pi / Real.sqrt curvature) :
    ‖mfderiv 𝓘(ℝ, ℝ) I
        (fun current => expMap (I := I) (M := M) p
          (radiusPath current • directionPath current)) parameter 1‖ ≤
      Real.sqrt (radialRate ^ 2 +
        (sn curvature (radiusPath parameter) *
          ‖angularDirection‖) ^ 2) := by
  let tangentPath : ℝ → TangentSpace I p :=
    fun current => radiusPath current • directionPath current
  have htangentDerivative : HasDerivAt tangentPath
      (radiusPath parameter • angularDirection +
        radialRate • directionPath parameter) parameter :=
    hradiusDerivative.smul hdirectionDerivative
  have htangentMDifferentiable : MDifferentiableAt 𝓘(ℝ, ℝ)
      𝓘(ℝ, TangentSpace I p) tangentPath parameter :=
    htangentDerivative.differentiableAt.mdifferentiableAt
  rw [show mfderiv 𝓘(ℝ, ℝ) I
      (fun current => expMap (I := I) (M := M) p
        (radiusPath current • directionPath current)) parameter 1 =
      expMapTangentMap (I := I) (M := M) p (tangentPath parameter)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p)
          tangentPath parameter 1) by
      exact mfderiv_expMap_endpointSweep
        (I := I) (M := M) p tangentPath parameter htangentMDifferentiable]
  rw [mfderiv_modelWithCornersSelf_apply_one, htangentDerivative.deriv]
  change ‖expMapTangentMap (I := I) (M := M) p
      (radiusPath parameter • directionPath parameter)
      (radiusPath parameter • angularDirection +
        radialRate • directionPath parameter)‖ ≤ _
  rw [add_comm]
  exact expMapTangentMap_polar_norm_le_model_of_lowerCurvature
    (I := I) (M := M) hdim cov htor hmet hpinch hcurvature hsectional p
      (directionPath parameter) angularDirection radialRate
      (radiusPath parameter) hdirectionUnit horthogonal hradiusPositive
      hradius hwindow

set_option maxHeartbeats 4000000 in
omit [Nonempty M] [IsRiemannianManifold I M] in
theorem riemannianEDist_expMap_polarPath_le_modelLength_of_lowerCurvature
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (p : M) (radiusPath radialRate : ℝ → ℝ)
    (directionPath angularDirection : ℝ → TangentSpace I p)
    {firstParameter lastParameter : ℝ} (modelLength : ENNReal)
    (hparameters : firstParameter ≤ lastParameter)
    (hliftSmooth : CMDiff[Icc firstParameter lastParameter] 1
      (fun current => expMap (I := I) (M := M) p
        (radiusPath current • directionPath current)))
    (hradiusDerivative : ∀ parameter ∈ Icc firstParameter lastParameter,
      HasDerivAt radiusPath (radialRate parameter) parameter)
    (hdirectionDerivative : ∀ parameter ∈ Icc firstParameter lastParameter,
      HasDerivAt directionPath (angularDirection parameter) parameter)
    (hdirectionUnit : ∀ parameter ∈ Icc firstParameter lastParameter,
      ‖directionPath parameter‖ = 1)
    (horthogonal : ∀ parameter ∈ Icc firstParameter lastParameter,
      inner ℝ (angularDirection parameter) (directionPath parameter) = 0)
    (hradiusPositive : ∀ parameter ∈ Icc firstParameter lastParameter,
      0 < radiusPath parameter)
    (hradius : ∀ parameter ∈ Icc firstParameter lastParameter,
      radiusPath parameter < Real.pi / 2)
    (hwindow : ∀ parameter ∈ Icc firstParameter lastParameter,
      radiusPath parameter < Real.pi / Real.sqrt curvature)
    (hmodelLength :
      ∫⁻ parameter in Icc firstParameter lastParameter,
          ENNReal.ofReal (Real.sqrt ((radialRate parameter) ^ 2 +
            (sn curvature (radiusPath parameter) *
              ‖angularDirection parameter‖) ^ 2)) ≤
        modelLength) :
    Manifold.riemannianEDist I
        (expMap (I := I) (M := M) p
          (radiusPath firstParameter • directionPath firstParameter))
        (expMap (I := I) (M := M) p
          (radiusPath lastParameter • directionPath lastParameter)) ≤
      modelLength := by
  let liftedPath : ℝ → M := fun current =>
    expMap (I := I) (M := M) p
      (radiusPath current • directionPath current)
  have hdistance : Manifold.riemannianEDist I
      (liftedPath firstParameter) (liftedPath lastParameter) ≤
      Manifold.pathELength I liftedPath firstParameter lastParameter :=
    Manifold.riemannianEDist_le_pathELength
      hliftSmooth rfl rfl hparameters
  apply hdistance.trans
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  apply (MeasureTheory.setLIntegral_mono' measurableSet_Icc
    (fun parameter hparameter => ?_)).trans hmodelLength
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal
    (mfderiv_expMap_polarPath_norm_le_model_of_lowerCurvature
      (I := I) (M := M) hdim cov htor hmet hpinch hcurvature hsectional
        p radiusPath directionPath parameter (radialRate parameter)
        (angularDirection parameter)
        (hradiusDerivative parameter hparameter)
        (hdirectionDerivative parameter hparameter)
        (hdirectionUnit parameter hparameter)
        (horthogonal parameter hparameter)
        (hradiusPositive parameter hparameter)
        (hradius parameter hparameter) (hwindow parameter hparameter))

set_option maxHeartbeats 6000000 in
omit [Nonempty M] in
theorem localWeakHingeDistanceInequality_of_lowerCurvature_northern
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (p : M) (first last : TangentSpace I p)
    (firstRadius lastRadius : ℝ)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hfirstRadiusPositive : 0 < firstRadius)
    (hlastRadiusPositive : 0 < lastRadius)
    (hfirstRadiusBound : firstRadius < lowerCurvatureLocalRadius curvature)
    (hlastRadiusBound : lastRadius < lowerCurvatureLocalRadius curvature)
    (hanglePositive : 0 < modelHingeAngle curvature
      firstRadius lastRadius first last)
    (hanglePi : modelHingeAngle curvature
      firstRadius lastRadius first last < Real.pi)
    (hheight : ∀ time ∈ Icc (0 : ℝ)
        (modelHingeAngle curvature firstRadius lastRadius first last),
      sphericalInterpolationHeight
          (modelPolarPoint curvature firstRadius first)
          (modelPolarPoint curvature lastRadius last)
          (modelHingeAngle curvature firstRadius lastRadius first last) time ∈
        Ioo (0 : ℝ) 1) :
    dist
        (expMap (I := I) (M := M) p (firstRadius • first))
        (expMap (I := I) (M := M) p (lastRadius • last)) ≤
      modelHingeDistance curvature firstRadius lastRadius first last := by
  let firstPoint := modelPolarPoint curvature firstRadius first
  let lastPoint := modelPolarPoint curvature lastRadius last
  let angle := modelHingeAngle curvature firstRadius lastRadius first last
  let interval := Icc (0 : ℝ) angle
  let radiusPath :=
    sphericalInterpolationRadius curvature firstPoint lastPoint angle
  let directionPath :=
    sphericalInterpolationDirection firstPoint lastPoint angle
  let radialRate : ℝ → ℝ := fun time => deriv radiusPath time
  let angularDirection : ℝ → TangentSpace I p :=
    fun time => deriv directionPath time
  have hsqrtPositive : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hfirstPointNorm : ‖firstPoint‖ = 1 :=
    modelPolarPoint_norm curvature firstRadius first hfirstUnit
  have hlastPointNorm : ‖lastPoint‖ = 1 :=
    modelPolarPoint_norm curvature lastRadius last hlastUnit
  have hinner : inner ℝ firstPoint lastPoint = Real.cos angle := by
    symm
    exact cos_modelHingeAngle curvature firstRadius lastRadius first last
      hfirstUnit hlastUnit
  have hsinPositive : 0 < Real.sin angle :=
    Real.sin_pos_of_pos_of_lt_pi hanglePositive hanglePi
  have hlocalDiameter :
      lowerCurvatureLocalRadius curvature <
        Real.pi / Real.sqrt curvature := by
    exact (show lowerCurvatureLocalRadius curvature <
        3 * lowerCurvatureLocalRadius curvature by
          nlinarith [lowerCurvatureLocalRadius_pos hcurvature]).trans
      (three_mul_lowerCurvatureLocalRadius_lt_modelDiameter hcurvature)
  have hfirstRadiusWindow :
      firstRadius < Real.pi / Real.sqrt curvature :=
    hfirstRadiusBound.trans hlocalDiameter
  have hlastRadiusWindow :
      lastRadius < Real.pi / Real.sqrt curvature :=
    hlastRadiusBound.trans hlocalDiameter
  have hradiusFirst : radiusPath 0 = firstRadius := by
    change modelPolarRadius curvature
      (sphericalInterpolation firstPoint lastPoint angle 0) = firstRadius
    rw [sphericalInterpolation_zero firstPoint lastPoint hsinPositive.ne']
    exact modelPolarRadius_modelPolarPoint hcurvature hfirstRadiusPositive.le
      hfirstRadiusWindow.le first
  have hradiusLast : radiusPath angle = lastRadius := by
    change modelPolarRadius curvature
      (sphericalInterpolation firstPoint lastPoint angle angle) = lastRadius
    rw [sphericalInterpolation_angle firstPoint lastPoint hsinPositive.ne']
    exact modelPolarRadius_modelPolarPoint hcurvature hlastRadiusPositive.le
      hlastRadiusWindow.le last
  have hdirectionFirst : directionPath 0 = first := by
    change modelPolarDirection
      (sphericalInterpolation firstPoint lastPoint angle 0) = first
    rw [sphericalInterpolation_zero firstPoint lastPoint hsinPositive.ne']
    exact modelPolarDirection_modelPolarPoint hcurvature hfirstRadiusPositive
      hfirstRadiusWindow first hfirstUnit
  have hdirectionLast : directionPath angle = last := by
    change modelPolarDirection
      (sphericalInterpolation firstPoint lastPoint angle angle) = last
    rw [sphericalInterpolation_angle firstPoint lastPoint hsinPositive.ne']
    exact modelPolarDirection_modelPolarPoint hcurvature hlastRadiusPositive
      hlastRadiusWindow last hlastUnit
  have hhorizontalNonzero : ∀ time ∈ interval,
      sphericalInterpolationHorizontal firstPoint lastPoint angle time ≠ 0 := by
    intro time htime
    have hnorm := sphericalInterpolation_norm firstPoint lastPoint hanglePositive
      hanglePi hfirstPointNorm hlastPointNorm hinner time
    have hpositive : 0 < ‖sphericalInterpolationHorizontal
        firstPoint lastPoint angle time‖ := by
      simpa only [← sphericalInterpolation_snd] using
        modelPolarAmbient_snd_norm_pos
          (sphericalInterpolation firstPoint lastPoint angle time) hnorm
          (hheight time htime).1 (hheight time htime).2
    exact norm_pos_iff.mp hpositive
  have hradiusContDiff : ContDiffOn ℝ 1 radiusPath interval :=
    sphericalInterpolationRadius_contDiffOn curvature firstPoint lastPoint angle
      interval (fun time htime => ⟨by linarith [(hheight time htime).1],
        (hheight time htime).2⟩)
  have hdirectionContDiff : ContDiffOn ℝ 1 directionPath interval :=
    sphericalInterpolationDirection_contDiffOn firstPoint lastPoint angle
      interval hhorizontalNonzero
  have hliftSmooth : CMDiff[interval] 1
      (fun time => expMap (I := I) (M := M) p
        (radiusPath time • directionPath time)) := by
    have htangentContDiff : ContDiffOn ℝ 1
        (fun time => radiusPath time • directionPath time) interval :=
      hradiusContDiff.smul hdirectionContDiff
    have hexponential : ContMDiff 𝓘(ℝ, TangentSpace I p) I 1
        (fun tangent => expMap (I := I) (M := M) p tangent) :=
      (expMapFiber_contMDiff_two (I := I) (M := M) p).of_le (by norm_num)
    exact hexponential.comp_contMDiffOn htangentContDiff.contMDiffOn
  have hradiusDerivative : ∀ time ∈ interval,
      HasDerivAt radiusPath (radialRate time) time := by
    intro time htime
    exact (sphericalInterpolationRadius_differentiableAt curvature firstPoint
      lastPoint angle time (by linarith [(hheight time htime).1])
        (by linarith [(hheight time htime).2])).hasDerivAt
  have hdirectionDerivative : ∀ time ∈ interval,
      HasDerivAt directionPath (angularDirection time) time := by
    intro time htime
    exact (sphericalInterpolationDirection_differentiableAt firstPoint lastPoint
      angle time (hhorizontalNonzero time htime)).hasDerivAt
  have hdirectionUnit : ∀ time ∈ interval, ‖directionPath time‖ = 1 := by
    intro time htime
    change ‖modelPolarDirection
      (sphericalInterpolation firstPoint lastPoint angle time)‖ = 1
    have hnorm := sphericalInterpolation_norm firstPoint lastPoint hanglePositive
      hanglePi hfirstPointNorm hlastPointNorm hinner time
    exact modelPolarDirection_norm _
      (modelPolarAmbient_snd_norm_pos _ hnorm
        (hheight time htime).1 (hheight time htime).2)
  have horthogonal : ∀ time ∈ interval,
      inner ℝ (angularDirection time) (directionPath time) = 0 := by
    intro time htime
    exact inner_deriv_normalizedPath_eq_zero
      (sphericalInterpolationHorizontal firstPoint lastPoint angle) time
      (by unfold sphericalInterpolationHorizontal; fun_prop)
      (hhorizontalNonzero time htime)
  have hradiusPositive : ∀ time ∈ interval, 0 < radiusPath time := by
    intro time htime
    change 0 < modelPolarRadius curvature
      (sphericalInterpolation firstPoint lastPoint angle time)
    exact modelPolarRadius_pos hcurvature _ (hheight time htime).2
  have hradiusBound : ∀ time ∈ interval,
      radiusPath time ≤ 2 * firstRadius + lastRadius := by
    intro time htime
    exact sphericalInterpolationRadius_le_two_mul_add hcurvature first last
      hfirstUnit hlastUnit hfirstRadiusPositive.le hlastRadiusPositive.le
      hfirstRadiusWindow.le hlastRadiusWindow.le hanglePositive hanglePi rfl
      htime
  have hradiiLocal :
      2 * firstRadius + lastRadius <
        3 * lowerCurvatureLocalRadius curvature := by
    nlinarith
  have hradiusHalfPi : ∀ time ∈ interval,
      radiusPath time < Real.pi / 2 := by
    intro time htime
    exact (hradiusBound time htime).trans_lt
      (hradiiLocal.trans
        (three_mul_lowerCurvatureLocalRadius_lt_pi_div_two curvature))
  have hradiusWindow : ∀ time ∈ interval,
      radiusPath time < Real.pi / Real.sqrt curvature := by
    intro time htime
    exact (hradiusBound time htime).trans_lt
      (hradiiLocal.trans
        (three_mul_lowerCurvatureLocalRadius_lt_modelDiameter hcurvature))
  have hmodelLength :
      ∫⁻ time in interval,
          ENNReal.ofReal (Real.sqrt ((radialRate time) ^ 2 +
            (sn curvature (radiusPath time) *
              ‖angularDirection time‖) ^ 2)) ≤
        ENNReal.ofReal
          (modelHingeDistance curvature firstRadius lastRadius first last) := by
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Icc
      (fun time htime => by
        exact congrArg ENNReal.ofReal
          (sphericalInterpolation_modelSpeed hcurvature firstPoint lastPoint
            hanglePositive hanglePi hfirstPointNorm hlastPointNorm hinner time
              (hheight time htime).1 (hheight time htime).2)),
      MeasureTheory.setLIntegral_const, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.sqrt curvature)]
    change ENNReal.ofReal ((1 / Real.sqrt curvature) * angle) ≤
      ENNReal.ofReal (angle / Real.sqrt curvature)
    rw [show (1 / Real.sqrt curvature) * angle =
      angle / Real.sqrt curvature by ring]
  have hcomparison :=
    riemannianEDist_expMap_polarPath_le_modelLength_of_lowerCurvature
      (I := I) (M := M) hdim cov htor hmet hpinch hcurvature hsectional p
      radiusPath radialRate directionPath angularDirection
      (ENNReal.ofReal
        (modelHingeDistance curvature firstRadius lastRadius first last))
      hanglePositive.le hliftSmooth hradiusDerivative hdirectionDerivative
      hdirectionUnit horthogonal hradiusPositive hradiusHalfPi hradiusWindow
      hmodelLength
  rw [hradiusFirst, hradiusLast, hdirectionFirst, hdirectionLast] at hcomparison
  have hconverted : ENNReal.ofReal
      (dist (expMap (I := I) (M := M) p (firstRadius • first))
        (expMap (I := I) (M := M) p (lastRadius • last))) ≤
      ENNReal.ofReal
        (modelHingeDistance curvature firstRadius lastRadius first last) := by
    simpa only [← IsRiemannianManifold.out, edist_dist] using hcomparison
  exact (ENNReal.ofReal_le_ofReal_iff
    (modelHingeDistance_nonneg curvature firstRadius lastRadius first last)).mp
      hconverted

set_option maxHeartbeats 6000000 in
omit [Nonempty M] in
theorem localWeakHingeDistanceInequality_of_lowerCurvature_nonantipodal
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (p : M) (first last : TangentSpace I p)
    (firstRadius lastRadius : ℝ)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hfirstRadiusPositive : 0 < firstRadius)
    (hlastRadiusPositive : 0 < lastRadius)
    (hfirstRadiusBound : firstRadius < lowerCurvatureLocalRadius curvature)
    (hlastRadiusBound : lastRadius < lowerCurvatureLocalRadius curvature)
    (hmodelPointsNe :
      modelPolarPoint curvature firstRadius first ≠
        modelPolarPoint curvature lastRadius last)
    (hdirectionsNotAntipodal : first ≠ -last) :
    dist
        (expMap (I := I) (M := M) p (firstRadius • first))
        (expMap (I := I) (M := M) p (lastRadius • last)) ≤
      modelHingeDistance curvature firstRadius lastRadius first last := by
  let firstPoint := modelPolarPoint curvature firstRadius first
  let lastPoint := modelPolarPoint curvature lastRadius last
  let angle := modelHingeAngle curvature firstRadius lastRadius first last
  have hfirstPointNorm : ‖firstPoint‖ = 1 :=
    modelPolarPoint_norm curvature firstRadius first hfirstUnit
  have hlastPointNorm : ‖lastPoint‖ = 1 :=
    modelPolarPoint_norm curvature lastRadius last hlastUnit
  have hfirstNorthern :
      firstRadius < Real.pi / 2 / Real.sqrt curvature :=
    hfirstRadiusBound.trans (lowerCurvatureLocalRadius_lt_northern hcurvature)
  have hlastNorthern :
      lastRadius < Real.pi / 2 / Real.sqrt curvature :=
    hlastRadiusBound.trans (lowerCurvatureLocalRadius_lt_northern hcurvature)
  have hfirstHeight : 0 < firstPoint.fst :=
    modelPolarPoint_fst_pos hcurvature hfirstRadiusPositive hfirstNorthern first
  have hlastHeight : 0 < lastPoint.fst :=
    modelPolarPoint_fst_pos hcurvature hlastRadiusPositive hlastNorthern last
  have hanglePositive : 0 < angle :=
    modelHingeAngle_pos_of_ne curvature firstRadius lastRadius first last
      hfirstUnit hlastUnit hmodelPointsNe
  have hanglePi : angle < Real.pi :=
    modelHingeAngle_lt_pi_of_fst_pos curvature firstRadius lastRadius first last
      hfirstUnit hlastUnit hfirstHeight hlastHeight
  have hdirectionInner : -1 < inner ℝ first last := by
    have hinnerNe : inner ℝ first last ≠ -1 := by
      exact fun hinner => hdirectionsNotAntipodal
        ((inner_eq_neg_one_iff_of_norm_eq_one hfirstUnit hlastUnit).1 hinner)
    exact lt_of_le_of_ne
      (neg_one_le_real_inner_of_norm_eq_one hfirstUnit hlastUnit) hinnerNe.symm
  have hfirstSin : 0 < Real.sin (Real.sqrt curvature * firstRadius) :=
    modelPolarPoint_sin_pos hcurvature hfirstRadiusPositive hfirstNorthern
  have hlastSin : 0 < Real.sin (Real.sqrt curvature * lastRadius) :=
    modelPolarPoint_sin_pos hcurvature hlastRadiusPositive hlastNorthern
  have hinner : inner ℝ firstPoint lastPoint = Real.cos angle := by
    symm
    exact cos_modelHingeAngle curvature firstRadius lastRadius first last
      hfirstUnit hlastUnit
  have hheight : ∀ time ∈ Icc (0 : ℝ) angle,
      sphericalInterpolationHeight firstPoint lastPoint angle time ∈
        Ioo (0 : ℝ) 1 := by
    intro time htime
    have hhorizontal :
        sphericalInterpolationHorizontal firstPoint lastPoint angle time ≠ 0 :=
      sphericalInterpolationHorizontal_ne_zero_of_inner_gt_neg_one
        curvature firstRadius lastRadius first last hanglePositive hanglePi
          hfirstUnit hlastUnit hdirectionInner hfirstSin hlastSin htime
    exact ⟨sphericalInterpolationHeight_pos firstPoint lastPoint hanglePositive
      hanglePi hfirstHeight hlastHeight htime,
      sphericalInterpolationHeight_lt_one_of_horizontal_ne_zero
        firstPoint lastPoint hanglePositive hanglePi hfirstPointNorm
        hlastPointNorm hinner hhorizontal⟩
  exact localWeakHingeDistanceInequality_of_lowerCurvature_northern
    (I := I) (M := M) hdim cov htor hmet hpinch hcurvature hsectional p
      first last firstRadius lastRadius hfirstUnit hlastUnit
      hfirstRadiusPositive hlastRadiusPositive hfirstRadiusBound
      hlastRadiusBound hanglePositive hanglePi hheight

set_option maxHeartbeats 6000000 in
omit [Nonempty M] in
theorem localWeakHingeDistanceInequality_of_lowerCurvature
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (p : M) (first last : TangentSpace I p)
    (firstRadius lastRadius : ℝ)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hfirstRadiusPositive : 0 < firstRadius)
    (hlastRadiusPositive : 0 < lastRadius)
    (hfirstRadiusBound : firstRadius < lowerCurvatureLocalRadius curvature)
    (hlastRadiusBound : lastRadius < lowerCurvatureLocalRadius curvature) :
    dist
        (expMap (I := I) (M := M) p (firstRadius • first))
        (expMap (I := I) (M := M) p (lastRadius • last)) ≤
      modelHingeDistance curvature firstRadius lastRadius first last := by
  have hfirstNorthern :
      firstRadius < Real.pi / 2 / Real.sqrt curvature :=
    hfirstRadiusBound.trans (lowerCurvatureLocalRadius_lt_northern hcurvature)
  have hlastNorthern :
      lastRadius < Real.pi / 2 / Real.sqrt curvature :=
    hlastRadiusBound.trans (lowerCurvatureLocalRadius_lt_northern hcurvature)
  by_cases hmodelPoints :
      modelPolarPoint curvature firstRadius first =
        modelPolarPoint curvature lastRadius last
  · have hequal := modelPolarPoint_eq_of_northern hcurvature
      hfirstRadiusPositive hlastRadiusPositive hfirstNorthern hlastNorthern
      hfirstUnit hlastUnit hmodelPoints
    rw [hequal.1, hequal.2]
    simpa only [dist_self] using
      modelHingeDistance_nonneg curvature lastRadius lastRadius last last
  · by_cases hantipodal : first = -last
    · have hlast : last = -first := by
        simpa using (congrArg Neg.neg hantipodal).symm
      subst last
      have hfirstRadial := dist_expMap_unit_smul_le
        (I := I) (N := M) p first hfirstUnit hfirstRadiusPositive.le
      have hlastRadial := dist_expMap_unit_smul_le
        (I := I) (N := M) p (-first) (by simpa) hlastRadiusPositive.le
      have hsumBound :
          firstRadius + lastRadius ≤ Real.pi / Real.sqrt curvature := by
        have hlocalPositive := lowerCurvatureLocalRadius_pos hcurvature
        have hdiameter :=
          three_mul_lowerCurvatureLocalRadius_lt_modelDiameter hcurvature
        linarith
      calc
        dist (expMap (I := I) (M := M) p (firstRadius • first))
            (expMap (I := I) (M := M) p (lastRadius • -first)) ≤
            dist (expMap (I := I) (M := M) p (firstRadius • first)) p +
              dist p (expMap (I := I) (M := M) p (lastRadius • -first)) :=
          dist_triangle _ p _
        _ ≤ firstRadius + lastRadius :=
          add_le_add (by simpa only [dist_comm] using hfirstRadial) hlastRadial
        _ = modelHingeDistance curvature firstRadius lastRadius first (-first) :=
          (modelHingeDistance_antipodal first hcurvature hfirstUnit
            hfirstRadiusPositive.le hlastRadiusPositive.le hsumBound).symm
    · exact localWeakHingeDistanceInequality_of_lowerCurvature_nonantipodal
        (I := I) (M := M) hdim cov htor hmet hpinch hcurvature hsectional p
          first last firstRadius lastRadius hfirstUnit hlastUnit
          hfirstRadiusPositive hlastRadiusPositive hfirstRadiusBound
          hlastRadiusBound hmodelPoints hantipodal

end Submission.SphereTheorem
