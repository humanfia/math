import Submission.SphereTheorem.Jacobi
import Submission.SphereTheorem.MinimizingGeodesic

open LeanEval.Geometry.SphereTheorem
open scoped BigOperators Bundle ContDiff Interval Manifold Topology
open Bundle MeasureTheory Set CovariantDerivative Filter

namespace Submission.SphereTheorem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-- The radial Jacobi coefficient in constant curvature. -/
noncomputable def sn (curvature time : ℝ) : ℝ :=
  if 0 < curvature then
    Real.sin (Real.sqrt curvature * time) * (Real.sqrt curvature)⁻¹
  else if curvature = 0 then
    time
  else
    Real.sinh (Real.sqrt (-curvature) * time) * (Real.sqrt (-curvature))⁻¹

@[simp]
theorem sn_zero (curvature : ℝ) : sn curvature 0 = 0 := by
  simp [sn]

@[simp]
theorem sn_zero_curvature (time : ℝ) : sn 0 time = time := by
  simp [sn]

theorem sn_of_pos {curvature : ℝ} (hcurvature : 0 < curvature) (time : ℝ) :
    sn curvature time =
      Real.sin (Real.sqrt curvature * time) * (Real.sqrt curvature)⁻¹ := by
  simp [sn, hcurvature]

theorem sn_of_neg {curvature : ℝ} (hcurvature : curvature < 0) (time : ℝ) :
    sn curvature time =
      Real.sinh (Real.sqrt (-curvature) * time) * (Real.sqrt (-curvature))⁻¹ := by
  simp [sn, hcurvature.not_gt, hcurvature.ne]

theorem hasDerivAt_sn {curvature : ℝ} (hcurvature : 0 < curvature) (time : ℝ) :
    HasDerivAt (sn curvature) (Real.cos (Real.sqrt curvature * time)) time := by
  have hsqrt : Real.sqrt curvature ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hcurvature)
  have hinner : HasDerivAt (fun s : ℝ => Real.sqrt curvature * s)
      (Real.sqrt curvature) time := by
    simpa using (hasDerivAt_id time).const_mul (Real.sqrt curvature)
  have hsin := (Real.hasDerivAt_sin (Real.sqrt curvature * time)).comp time hinner
  have hscaled := hsin.const_mul (Real.sqrt curvature)⁻¹
  have hfun : (fun s => (Real.sqrt curvature)⁻¹ *
      (Real.sin ∘ fun u => Real.sqrt curvature * u) s) =ᶠ[𝓝 time] sn curvature :=
    Filter.Eventually.of_forall fun s => by
      rw [sn_of_pos hcurvature]
      dsimp only [Function.comp_apply]
      ring
  have hscaled' := hscaled.congr_of_eventuallyEq hfun.symm
  apply hscaled'.congr_deriv
  field_simp

theorem deriv_sn {curvature : ℝ} (hcurvature : 0 < curvature) (time : ℝ) :
    deriv (sn curvature) time = Real.cos (Real.sqrt curvature * time) :=
  (hasDerivAt_sn hcurvature time).deriv

@[simp]
theorem deriv_sn_zero {curvature : ℝ} (hcurvature : 0 < curvature) :
    deriv (sn curvature) 0 = 1 := by
  rw [deriv_sn hcurvature]
  simp

theorem hasDerivAt_deriv_sn {curvature : ℝ} (hcurvature : 0 < curvature) (time : ℝ) :
    HasDerivAt (fun s => deriv (sn curvature) s) (-curvature * sn curvature time) time := by
  have hsqrt : Real.sqrt curvature ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hcurvature)
  have hinner : HasDerivAt (fun s : ℝ => Real.sqrt curvature * s)
      (Real.sqrt curvature) time := by
    simpa using (hasDerivAt_id time).const_mul (Real.sqrt curvature)
  have hcos := (Real.hasDerivAt_cos (Real.sqrt curvature * time)).comp time hinner
  have hcos' : HasDerivAt (fun s => Real.cos (Real.sqrt curvature * s))
      (-curvature * sn curvature time) time := by
    apply hcos.congr_deriv
    rw [sn_of_pos hcurvature]
    have hratio : curvature * (Real.sqrt curvature)⁻¹ = Real.sqrt curvature := by
      rw [← div_eq_mul_inv]
      apply (div_eq_iff hsqrt).2
      rw [mul_comm, Real.mul_self_sqrt hcurvature.le]
    calc
      -Real.sin (Real.sqrt curvature * time) * Real.sqrt curvature =
          -(Real.sin (Real.sqrt curvature * time) * Real.sqrt curvature) := by ring
      _ = -(Real.sin (Real.sqrt curvature * time) *
          (curvature * (Real.sqrt curvature)⁻¹)) := by rw [hratio]
      _ = -curvature *
          (Real.sin (Real.sqrt curvature * time) * (Real.sqrt curvature)⁻¹) := by ring
  have hfun : (fun s => deriv (sn curvature) s) =
      (fun s => Real.cos (Real.sqrt curvature * s)) := by
    funext s
    exact deriv_sn hcurvature s
  rw [hfun]
  exact hcos'

theorem sn_ode {curvature : ℝ} (hcurvature : 0 < curvature) (time : ℝ) :
    deriv (fun s => deriv (sn curvature) s) time + curvature * sn curvature time = 0 := by
  rw [(hasDerivAt_deriv_sn hcurvature time).deriv]
  ring

theorem hasDerivAt_sn_of_neg {curvature : ℝ} (hcurvature : curvature < 0)
    (time : ℝ) :
    HasDerivAt (sn curvature) (Real.cosh (Real.sqrt (-curvature) * time)) time := by
  have hsqrtPos : 0 < Real.sqrt (-curvature) :=
    Real.sqrt_pos.2 (neg_pos.mpr hcurvature)
  have hsqrt : Real.sqrt (-curvature) ≠ 0 := ne_of_gt hsqrtPos
  have hinner : HasDerivAt (fun s : ℝ => Real.sqrt (-curvature) * s)
      (Real.sqrt (-curvature)) time := by
    simpa using (hasDerivAt_id time).const_mul (Real.sqrt (-curvature))
  have hsinh := (Real.hasDerivAt_sinh (Real.sqrt (-curvature) * time)).comp time hinner
  have hscaled := hsinh.const_mul (Real.sqrt (-curvature))⁻¹
  have hfun : (fun s => (Real.sqrt (-curvature))⁻¹ *
      (Real.sinh ∘ fun u => Real.sqrt (-curvature) * u) s) =ᶠ[𝓝 time]
        sn curvature := Filter.Eventually.of_forall fun s => by
    rw [sn_of_neg hcurvature]
    dsimp only [Function.comp_apply]
    ring
  have hscaled' := hscaled.congr_of_eventuallyEq hfun.symm
  apply hscaled'.congr_deriv
  field_simp

theorem deriv_sn_of_neg {curvature : ℝ} (hcurvature : curvature < 0)
    (time : ℝ) :
    deriv (sn curvature) time = Real.cosh (Real.sqrt (-curvature) * time) :=
  (hasDerivAt_sn_of_neg hcurvature time).deriv

theorem hasDerivAt_deriv_sn_of_neg {curvature : ℝ} (hcurvature : curvature < 0)
    (time : ℝ) :
    HasDerivAt (fun s => deriv (sn curvature) s)
      (-curvature * sn curvature time) time := by
  have hsqrtPos : 0 < Real.sqrt (-curvature) :=
    Real.sqrt_pos.2 (neg_pos.mpr hcurvature)
  have hsqrt : Real.sqrt (-curvature) ≠ 0 := ne_of_gt hsqrtPos
  have hinner : HasDerivAt (fun s : ℝ => Real.sqrt (-curvature) * s)
      (Real.sqrt (-curvature)) time := by
    simpa using (hasDerivAt_id time).const_mul (Real.sqrt (-curvature))
  have hcosh := (Real.hasDerivAt_cosh (Real.sqrt (-curvature) * time)).comp time hinner
  have hcosh' : HasDerivAt (fun s => Real.cosh (Real.sqrt (-curvature) * s))
      (-curvature * sn curvature time) time := by
    apply hcosh.congr_deriv
    rw [sn_of_neg hcurvature]
    have hratio : (-curvature) * (Real.sqrt (-curvature))⁻¹ =
        Real.sqrt (-curvature) := by
      rw [← div_eq_mul_inv]
      apply (div_eq_iff hsqrt).2
      rw [mul_comm, Real.mul_self_sqrt (neg_nonneg.mpr hcurvature.le)]
    calc
      Real.sinh (Real.sqrt (-curvature) * time) * Real.sqrt (-curvature) =
          Real.sinh (Real.sqrt (-curvature) * time) *
            ((-curvature) * (Real.sqrt (-curvature))⁻¹) := by rw [hratio]
      _ = -curvature *
          (Real.sinh (Real.sqrt (-curvature) * time) *
            (Real.sqrt (-curvature))⁻¹) := by ring
  have hfun : (fun s => deriv (sn curvature) s) =
      (fun s => Real.cosh (Real.sqrt (-curvature) * s)) := by
    funext s
    exact deriv_sn_of_neg hcurvature s
  rw [hfun]
  exact hcosh'

theorem sn_ode_of_neg {curvature : ℝ} (hcurvature : curvature < 0) (time : ℝ) :
    deriv (fun s => deriv (sn curvature) s) time + curvature * sn curvature time = 0 := by
  rw [(hasDerivAt_deriv_sn_of_neg hcurvature time).deriv]
  ring

theorem sn_ode_zero (time : ℝ) :
    deriv (fun s => deriv (sn 0) s) time + 0 * sn 0 time = 0 := by
  rw [show sn 0 = id by funext s; exact sn_zero_curvature s]
  simp

@[simp]
theorem deriv_sn_zero_curvature (time : ℝ) : deriv (sn 0) time = 1 := by
  rw [show sn 0 = id by funext s; exact sn_zero_curvature s]
  simp

theorem deriv_sn_at_zero (curvature : ℝ) : deriv (sn curvature) 0 = 1 := by
  by_cases hpos : 0 < curvature
  · exact deriv_sn_zero hpos
  by_cases hzero : curvature = 0
  · subst curvature
    exact deriv_sn_zero_curvature 0
  · have hneg : curvature < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hzero
    rw [deriv_sn_of_neg hneg]
    simp

theorem sn_ode_all (curvature time : ℝ) :
    deriv (fun s => deriv (sn curvature) s) time + curvature * sn curvature time = 0 := by
  by_cases hpos : 0 < curvature
  · exact sn_ode hpos time
  by_cases hzero : curvature = 0
  · subst curvature
    exact sn_ode_zero time
  · exact sn_ode_of_neg (lt_of_le_of_ne (le_of_not_gt hpos) hzero) time

theorem sn_pos_of_neg {curvature time : ℝ} (hcurvature : curvature < 0)
    (htime : 0 < time) :
    0 < sn curvature time := by
  have hsqrt : 0 < Real.sqrt (-curvature) :=
    Real.sqrt_pos.2 (neg_pos.mpr hcurvature)
  rw [sn_of_neg hcurvature]
  exact mul_pos (Real.sinh_pos_iff.mpr (mul_pos hsqrt htime)) (inv_pos.2 hsqrt)

theorem sn_pos {curvature time : ℝ} (hcurvature : 0 < curvature)
    (htime : 0 < time) (hlt : time < Real.pi / Real.sqrt curvature) :
    0 < sn curvature time := by
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hargpos : 0 < Real.sqrt curvature * time := mul_pos hsqrt htime
  have harglt : Real.sqrt curvature * time < Real.pi := by
    have hscaled := (lt_div_iff₀ hsqrt).mp hlt
    nlinarith
  rw [sn_of_pos hcurvature]
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hargpos harglt) (inv_pos.2 hsqrt)

theorem sn_lt_sn_one_of_one_lt_curvature
    {curvature time : ℝ} (hcurvature : 1 < curvature)
    (htime : 0 < time)
    (hwindow : time < Real.pi / Real.sqrt curvature) :
    sn curvature time < sn 1 time := by
  have hcurvaturePos : 0 < curvature := lt_trans zero_lt_one hcurvature
  have hsqrtPos : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvaturePos
  have hsqrtOne : 1 < Real.sqrt curvature := by
    exact (Real.lt_sqrt zero_le_one).2 (by simpa using hcurvature)
  have hscaledPos : 0 < Real.sqrt curvature * time := mul_pos hsqrtPos htime
  have hscaledPi : Real.sqrt curvature * time < Real.pi := by
    simpa [mul_comm] using (lt_div_iff₀ hsqrtPos).mp hwindow
  have htimePi : time < Real.pi :=
    (show time < Real.sqrt curvature * time by
      simpa [mul_comm] using lt_mul_of_one_lt_left htime hsqrtOne) |>.trans hscaledPi
  have hsecant := strictConcaveOn_sin_Icc.secant_strict_mono
    (show (0 : ℝ) ∈ Icc 0 Real.pi by exact ⟨le_rfl, Real.pi_pos.le⟩)
    (show time ∈ Icc 0 Real.pi by exact ⟨htime.le, htimePi.le⟩)
    (show Real.sqrt curvature * time ∈ Icc 0 Real.pi by
      exact ⟨hscaledPos.le, hscaledPi.le⟩)
    htime.ne' hscaledPos.ne'
    (by simpa [mul_comm] using lt_mul_of_one_lt_left htime hsqrtOne)
  have hsecant' : Real.sin (Real.sqrt curvature * time) /
      (Real.sqrt curvature * time) < Real.sin time / time := by
    simpa only [Real.sin_zero, sub_zero] using hsecant
  rw [sn_of_pos hcurvaturePos, sn_of_pos zero_lt_one, Real.sqrt_one, one_mul]
  simp only [inv_one, mul_one]
  have hscaled : Real.sin (Real.sqrt curvature * time) / Real.sqrt curvature <
      Real.sin time := by
    calc
      Real.sin (Real.sqrt curvature * time) / Real.sqrt curvature =
          time * (Real.sin (Real.sqrt curvature * time) /
            (Real.sqrt curvature * time)) := by field_simp
      _ < time * (Real.sin time / time) :=
        mul_lt_mul_of_pos_left hsecant' htime
      _ = Real.sin time := by field_simp
  simpa only [div_eq_mul_inv] using hscaled

noncomputable def modelSnWronskian (curvature time : ℝ) : ℝ :=
  deriv (sn curvature) time * sn 1 time -
    sn curvature time * deriv (sn 1) time

noncomputable def modelSnRatio (curvature time : ℝ) : ℝ :=
  sn curvature time / sn 1 time

theorem hasDerivAt_modelSnWronskian
    {curvature : ℝ} (hcurvature : 0 < curvature) (time : ℝ) :
    HasDerivAt (modelSnWronskian curvature)
      ((1 - curvature) * sn curvature time * sn 1 time) time := by
  unfold modelSnWronskian
  have hvalue := ((hasDerivAt_deriv_sn hcurvature time).mul
    (hasDerivAt_sn zero_lt_one time)).sub
      ((hasDerivAt_sn hcurvature time).mul
        (hasDerivAt_deriv_sn zero_lt_one time))
  change HasDerivAt (fun current =>
    deriv (sn curvature) current * sn 1 current -
      sn curvature current * deriv (sn 1) current) _ time at hvalue
  convert hvalue using 1
  rw [deriv_sn hcurvature time, deriv_sn zero_lt_one time,
    Real.sqrt_one, one_mul]
  ring

theorem lt_pi_of_lt_pi_div_sqrt
    {curvature time : ℝ} (hcurvature : 1 < curvature)
    (hwindow : time < Real.pi / Real.sqrt curvature) :
    time < Real.pi := by
  have hcurvaturePos : 0 < curvature := zero_lt_one.trans hcurvature
  have hsqrtPos : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvaturePos
  have hsqrtOne : 1 < Real.sqrt curvature :=
    (Real.lt_sqrt zero_le_one).2 (by simpa using hcurvature)
  have hpiDiv : Real.pi / Real.sqrt curvature < Real.pi := by
    rw [div_lt_iff₀ hsqrtPos]
    exact (by simpa [mul_comm] using
      lt_mul_of_one_lt_left Real.pi_pos hsqrtOne)
  exact hwindow.trans hpiDiv

theorem modelSnWronskian_neg
    {curvature time : ℝ} (hcurvature : 1 < curvature)
    (htime : 0 < time) (hwindow : time < Real.pi / Real.sqrt curvature) :
    modelSnWronskian curvature time < 0 := by
  have hcurvaturePos : 0 < curvature := zero_lt_one.trans hcurvature
  have hanti : StrictAntiOn (modelSnWronskian curvature) (Icc 0 time) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 time)
    · intro current _
      exact (hasDerivAt_modelSnWronskian hcurvaturePos current).continuousAt.continuousWithinAt
    · intro current hcurrent
      rw [interior_Icc] at hcurrent
      rw [(hasDerivAt_modelSnWronskian hcurvaturePos current).deriv]
      have hkpos : 0 < sn curvature current :=
        sn_pos hcurvaturePos hcurrent.1 (hcurrent.2.trans hwindow)
      have honepos : 0 < sn 1 current :=
        sn_pos zero_lt_one hcurrent.1 (by
          simpa only [Real.sqrt_one, div_one] using
            lt_pi_of_lt_pi_div_sqrt hcurvature (hcurrent.2.trans hwindow))
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (sub_neg.mpr hcurvature) hkpos) honepos
  have hlt := hanti
    (show (0 : ℝ) ∈ Icc 0 time from ⟨le_rfl, htime.le⟩)
    (show time ∈ Icc 0 time from ⟨htime.le, le_rfl⟩) htime
  have hzero : modelSnWronskian curvature 0 = 0 := by
    unfold modelSnWronskian
    rw [sn_zero, sn_zero]
    ring
  simpa only [hzero] using hlt

theorem hasDerivAt_modelSnRatio
    {curvature time : ℝ} (hcurvature : 0 < curvature)
    (hone : sn 1 time ≠ 0) :
    HasDerivAt (modelSnRatio curvature)
      (modelSnWronskian curvature time / (sn 1 time) ^ 2) time := by
  unfold modelSnRatio
  have hdiv := (hasDerivAt_sn hcurvature time).div
    (hasDerivAt_sn zero_lt_one time) hone
  change HasDerivAt (fun current => sn curvature current / sn 1 current) _ time at hdiv
  convert hdiv using 1
  unfold modelSnWronskian
  rw [deriv_sn hcurvature time, deriv_sn zero_lt_one time]

theorem modelSn_ratio_strict
    {curvature first last : ℝ} (hcurvature : 1 < curvature)
    (hfirst : 0 < first) (hfirstLast : first < last)
    (hwindow : last < Real.pi / Real.sqrt curvature) :
    sn curvature last * sn 1 first < sn 1 last * sn curvature first := by
  have hcurvaturePos : 0 < curvature := zero_lt_one.trans hcurvature
  have honePos (time : ℝ) (htime : 0 < time)
      (htimeWindow : time < Real.pi / Real.sqrt curvature) : 0 < sn 1 time :=
    sn_pos zero_lt_one htime (by
      simpa only [Real.sqrt_one, div_one] using
        lt_pi_of_lt_pi_div_sqrt hcurvature htimeWindow)
  have hanti : StrictAntiOn (modelSnRatio curvature) (Icc first last) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc first last)
    · intro time htime
      have htimePos : 0 < time := hfirst.trans_le htime.1
      have htimeWindow : time < Real.pi / Real.sqrt curvature :=
        htime.2.trans_lt hwindow
      exact (hasDerivAt_modelSnRatio hcurvaturePos
        (ne_of_gt (honePos time htimePos htimeWindow))).continuousAt.continuousWithinAt
    · intro time htime
      rw [interior_Icc] at htime
      have htimePos : 0 < time := hfirst.trans htime.1
      have htimeWindow : time < Real.pi / Real.sqrt curvature :=
        htime.2.trans hwindow
      rw [(hasDerivAt_modelSnRatio hcurvaturePos
        (ne_of_gt (honePos time htimePos htimeWindow))).deriv]
      exact div_neg_of_neg_of_pos
        (modelSnWronskian_neg hcurvature htimePos htimeWindow)
        (sq_pos_of_pos (honePos time htimePos htimeWindow))
  have hratio := hanti
    (show first ∈ Icc first last from ⟨le_rfl, hfirstLast.le⟩)
    (show last ∈ Icc first last from ⟨hfirstLast.le, le_rfl⟩)
    hfirstLast
  unfold modelSnRatio at hratio
  have hfirstOne := honePos first hfirst (hfirstLast.trans hwindow)
  have hlastOne := honePos last (hfirst.trans hfirstLast) hwindow
  simpa only [mul_comm] using (div_lt_div_iff₀ hlastOne hfirstOne).mp hratio

theorem sn_energy_of_pos {curvature : ℝ} (hcurvature : 0 < curvature)
    (time : ℝ) :
    deriv (sn curvature) time ^ 2 + curvature * sn curvature time ^ 2 = 1 := by
  rw [deriv_sn hcurvature, sn_of_pos hcurvature]
  have hsqrt : Real.sqrt curvature ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hcurvature)
  have hsquare : Real.sqrt curvature ^ 2 = curvature := Real.sq_sqrt hcurvature.le
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq (Real.sqrt curvature * time)]

omit [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem exists_orthonormalTwoFrame_curvature_pair_eq
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (x : M)
    (variation velocity : TangentSpace I x) (hvariation : variation ≠ 0)
    (hvelocity : ‖velocity‖ = 1)
    (horthogonal : inner ℝ variation velocity = 0) :
    ∃ frame : OrthonormalTwoFrame (I := I) (M := M),
      inner ℝ (curvatureAt (I := I) cov htor x variation velocity velocity)
          variation =
        ‖variation‖ ^ 2 * sectionalCurvature (I := I) cov htor frame := by
  let normalized := NormedSpace.normalize variation
  have hnormalized : ‖normalized‖ = 1 := NormedSpace.norm_normalize hvariation
  have hnormalizedOrthogonal : inner ℝ normalized velocity = 0 := by
    simp only [normalized, NormedSpace.normalize, real_inner_smul_left,
      horthogonal, mul_zero]
  let frame : OrthonormalTwoFrame (I := I) (M := M) :=
    ⟨⟨x, (normalized, velocity)⟩, by
      refine ⟨?_, ?_, hnormalizedOrthogonal⟩
      · rw [real_inner_self_eq_norm_sq, hnormalized]
        norm_num
      · rw [real_inner_self_eq_norm_sq, hvelocity]
        norm_num⟩
  refine ⟨frame, ?_⟩
  have hvariationDecomposition : ‖variation‖ • normalized = variation :=
    NormedSpace.norm_smul_normalize variation
  calc
    inner ℝ (curvatureAt (I := I) cov htor x variation velocity velocity)
        variation =
        inner ℝ (curvatureAt (I := I) cov htor x
          (‖variation‖ • normalized) velocity velocity)
          (‖variation‖ • normalized) := by rw [hvariationDecomposition]
    _ = ‖variation‖ ^ 2 * sectionalCurvature (I := I) cov htor frame := by
      simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left,
        real_inner_smul_right, sectionalCurvature, frame]
      ring

omit [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curvature_pair_le_of_sectionalCurvature_le
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (bound : ℝ)
    (hbound : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      sectionalCurvature (I := I) cov htor frame ≤ bound)
    (x : M) (variation velocity : TangentSpace I x)
    (hvelocity : ‖velocity‖ = 1)
    (horthogonal : inner ℝ variation velocity = 0) :
    inner ℝ (curvatureAt (I := I) cov htor x variation velocity velocity)
        variation ≤
      bound * inner ℝ variation variation := by
  by_cases hvariation : variation = 0
  · subst variation
    simp
  obtain ⟨frame, hpair⟩ := exists_orthonormalTwoFrame_curvature_pair_eq
    (I := I) (M := M) cov htor x variation velocity hvariation hvelocity horthogonal
  rw [hpair, real_inner_self_eq_norm_sq]
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left (hbound frame) (sq_nonneg ‖variation‖)

omit [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curvature_pair_ge_of_le_sectionalCurvature
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (bound : ℝ)
    (hbound : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      bound ≤ sectionalCurvature (I := I) cov htor frame)
    (x : M) (variation velocity : TangentSpace I x)
    (hvelocity : ‖velocity‖ = 1)
    (horthogonal : inner ℝ variation velocity = 0) :
    bound * inner ℝ variation variation ≤
      inner ℝ (curvatureAt (I := I) cov htor x variation velocity velocity)
        variation := by
  by_cases hvariation : variation = 0
  · subst variation
    simp
  obtain ⟨frame, hpair⟩ := exists_orthonormalTwoFrame_curvature_pair_eq
    (I := I) (M := M) cov htor x variation velocity hvariation hvelocity horthogonal
  rw [hpair, real_inner_self_eq_norm_sq]
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left (hbound frame) (sq_nonneg ‖variation‖)

omit [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem curvature_pair_le_four
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hpinch : QuarterPinched cov)
    (x : M) (variation velocity : TangentSpace I x)
    (hvelocity : ‖velocity‖ = 1)
    (horthogonal : inner ℝ variation velocity = 0) :
    inner ℝ (curvatureAt (I := I) cov htor x variation velocity velocity)
        variation ≤
      4 * inner ℝ variation variation := by
  exact curvature_pair_le_of_sectionalCurvature_le
    (I := I) (M := M) cov htor 4
      (sectionalCurvature_le_four (I := I) cov htor hpinch) x variation velocity
      hvelocity horthogonal

omit [I.Boundaryless] in
theorem pinchingConstant_mul_inner_le_curvature_pair
    [RegularSpace M] [SigmaCompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (x : M) (variation velocity : TangentSpace I x)
    (hvelocity : ‖velocity‖ = 1)
    (horthogonal : inner ℝ variation velocity = 0) :
    pinchingConstant (I := I) hdim cov htor * inner ℝ variation variation ≤
      inner ℝ (curvatureAt (I := I) cov htor x variation velocity velocity)
        variation := by
  exact curvature_pair_ge_of_le_sectionalCurvature
    (I := I) (M := M) cov htor (pinchingConstant (I := I) hdim cov htor)
      (pinchingConstant_le_sectionalCurvature (I := I) hdim cov htor)
      x variation velocity hvelocity horthogonal

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem fieldAlong_inner_self_hasDerivAt
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : Continuous curve)
    (hposition : DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field time) :
    HasDerivAt (fun current => inner ℝ (field current) (field current))
      (2 * inner ℝ
        (covariantDerivativeAlong (I := I) (M := M) curve field time)
        (field time)) time := by
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
    ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time), hposition⟩
  have hcoordinate : DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) (curve time) curve field) time :=
    (fieldAlongDifferentiableAt_iff_inChart
      (I := I) (curve time) curve field time hcurve
        (mem_extChartAt_source (curve time)) hcurveDifferentiable).mp hfield
  have hinnerDifferentiable := fieldAlong_inner_differentiableAt
    (I := I) (M := M) curve field field time hcurve.continuousAt hposition
      hcoordinate hcoordinate
  have hderivative := covariantDerivativeAlong_metric
    (I := I) (M := M) curve field field time hcurve.continuousAt hposition
      hcoordinate hcoordinate
  apply hinnerDifferentiable.hasDerivAt.congr_deriv
  rw [hderivative, real_inner_comm (field time)]
  ring

noncomputable def radialComparisonScalar
    (curvature source last time : ℝ) : ℝ :=
  sn curvature (time - source) / sn curvature (last - source)

noncomputable def radialComparisonField
    (curvature source last : ℝ) (curve : ℝ → M)
    (parallel : FieldAlong (I := I) curve) : FieldAlong (I := I) curve :=
  fun time => radialComparisonScalar curvature source last time • parallel time

theorem radialComparisonScalar_source
    (curvature source last : ℝ) :
    radialComparisonScalar curvature source last source = 0 := by
  simp [radialComparisonScalar]

theorem radialComparisonScalar_last
    (curvature source last : ℝ)
    (hmodel : sn curvature (last - source) ≠ 0) :
    radialComparisonScalar curvature source last last = 1 := by
  simp [radialComparisonScalar, hmodel]

theorem hasDerivAt_sn_sub_source
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (source time : ℝ) :
    HasDerivAt (fun current => sn curvature (current - source))
      (deriv (sn curvature) (time - source)) time := by
  have hshift : HasDerivAt (fun current : ℝ => current - source) 1 time := by
    simpa using (hasDerivAt_id time).sub_const source
  have hsn := (hasDerivAt_sn hcurvature (time - source)).comp time hshift
  change HasDerivAt (fun current : ℝ => sn curvature (current - source))
    (Real.cos (Real.sqrt curvature * (time - source)) * 1) time at hsn
  rw [mul_one, ← deriv_sn hcurvature] at hsn
  exact hsn

theorem hasDerivAt_radialComparisonScalar
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (source last time : ℝ) :
    HasDerivAt (radialComparisonScalar curvature source last)
      (deriv (sn curvature) (time - source) /
        sn curvature (last - source)) time := by
  unfold radialComparisonScalar
  simpa only [div_eq_mul_inv] using
    (hasDerivAt_sn_sub_source hcurvature source time).mul_const
      (sn curvature (last - source))⁻¹

theorem hasDerivAt_deriv_sn_sub_source
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (source time : ℝ) :
    HasDerivAt (fun current => deriv (sn curvature) (current - source))
      (-curvature * sn curvature (time - source)) time := by
  have hshift : HasDerivAt (fun current : ℝ => current - source) 1 time := by
    simpa using (hasDerivAt_id time).sub_const source
  have hsn := (hasDerivAt_deriv_sn hcurvature (time - source)).comp time hshift
  change HasDerivAt (fun current : ℝ => deriv (sn curvature) (current - source))
    ((-curvature * sn curvature (time - source)) * 1) time at hsn
  simpa only [mul_one] using hsn

theorem hasDerivAt_sn_mul_deriv_sn_sub_source
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (source time : ℝ) :
    HasDerivAt
      (fun current => sn curvature (current - source) *
        deriv (sn curvature) (current - source))
      ((deriv (sn curvature) (time - source)) ^ 2 -
        curvature * (sn curvature (time - source)) ^ 2) time := by
  have hproduct := (hasDerivAt_sn_sub_source hcurvature source time).mul
    (hasDerivAt_deriv_sn_sub_source hcurvature source time)
  apply hproduct.congr_deriv
  ring

theorem integral_modelIndexDensity
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {source last : ℝ} (hsourceLast : source ≤ last) :
    (∫ time in source..last,
      ((deriv (sn curvature) (time - source)) ^ 2 -
        curvature * (sn curvature (time - source)) ^ 2)) =
      sn curvature (last - source) *
        deriv (sn curvature) (last - source) := by
  let primitive : ℝ → ℝ := fun time =>
    sn curvature (time - source) * deriv (sn curvature) (time - source)
  let density : ℝ → ℝ := fun time =>
    (deriv (sn curvature) (time - source)) ^ 2 -
      curvature * (sn curvature (time - source)) ^ 2
  have hderivative (time : ℝ) : HasDerivAt primitive (density time) time := by
    exact hasDerivAt_sn_mul_deriv_sn_sub_source hcurvature source time
  have hcontinuous : ContinuousOn primitive (Icc source last) :=
    fun time _ => (hderivative time).continuousAt.continuousWithinAt
  have hdensityContinuous : Continuous density := continuous_iff_continuousAt.2 fun time => by
    have hsn := (hasDerivAt_sn_sub_source hcurvature source time).continuousAt
    have hsnDerivative :=
      (hasDerivAt_deriv_sn_sub_source hcurvature source time).continuousAt
    exact (hsnDerivative.pow 2).sub (continuousAt_const.mul (hsn.pow 2))
  have hintegrable : IntervalIntegrable density volume source last :=
    hdensityContinuous.intervalIntegrable source last
  have hfundamental := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hsourceLast hcontinuous
      (fun time _ => hderivative time) hintegrable
  simpa only [primitive, density, sub_self, sn_zero, zero_mul, sub_zero] using hfundamental

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem covariantDerivativeAlong_radialComparisonField
    (curve : ℝ → M) (parallel : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (source last time : ℝ) (hcurve : Continuous curve)
    (hparallel : IsParallelAlong (I := I) (M := M) curve parallel) :
    covariantDerivativeAlong (I := I) (M := M) curve
        (radialComparisonField curvature source last curve parallel) time =
      (deriv (sn curvature) (time - source) /
        sn curvature (last - source)) • parallel time := by
  have hparallelAt := hparallel time (Set.mem_univ time)
  change covariantDerivativeAlong (I := I) (M := M) curve
      (fun current => radialComparisonScalar curvature source last current • parallel current)
      time = _
  rw [covariantDerivativeAlong_smul
    (I := I) (M := M) curve parallel
      (radialComparisonScalar curvature source last) time hcurve.continuousAt]
  · rw [(hasDerivAt_radialComparisonScalar hcurvature source last time).deriv,
      hparallelAt.2.2, smul_zero, add_zero]
  · have hcurveDifferentiable := hparallelAt.1
    exact (fieldAlongDifferentiableAt_iff_inChart
      (I := I) (curve time) curve parallel time hcurve
        (mem_extChartAt_source (curve time)) hcurveDifferentiable).mp hparallelAt.2.1
  · exact (hasDerivAt_radialComparisonScalar
      hcurvature source last time).differentiableAt

theorem radialComparison_indexFormIntegrand_le
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (parallel : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (source last time : ℝ) (hcurve : Continuous curve)
    (hparallel : IsParallelAlong (I := I) (M := M) curve parallel)
    (hvelocity : ‖curveVelocity (I := I) curve time‖ = 1)
    (hnormal : inner ℝ (parallel time)
      (curveVelocity (I := I) curve time) = 0)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame) :
    indexFormIntegrand (I := I) (M := M) cov htor curve
        (radialComparisonField curvature source last curve parallel)
        (radialComparisonField curvature source last curve parallel) time ≤
      ((deriv (sn curvature) (time - source)) ^ 2 -
          curvature * (sn curvature (time - source)) ^ 2) /
        (sn curvature (last - source)) ^ 2 *
          inner ℝ (parallel time) (parallel time) := by
  let velocity := curveVelocity (I := I) curve time
  let scalar := radialComparisonScalar curvature source last time
  let scalarDerivative := deriv (sn curvature) (time - source) /
    sn curvature (last - source)
  have hcurvaturePair := curvature_pair_ge_of_le_sectionalCurvature
    (I := I) (M := M) cov htor curvature hsectional (curve time)
      (radialComparisonField curvature source last curve parallel time)
      velocity hvelocity (by
        change inner ℝ
          (radialComparisonScalar curvature source last time • parallel time)
          (curveVelocity (I := I) curve time) = 0
        simp only [real_inner_smul_left, hnormal, mul_zero])
  have hderivative := covariantDerivativeAlong_radialComparisonField
    (I := I) (M := M) curve parallel hcurvature source last time hcurve hparallel
  unfold indexFormIntegrand
  rw [hderivative]
  have hbound := sub_le_sub_left hcurvaturePair
    (inner ℝ (scalarDerivative • parallel time) (scalarDerivative • parallel time))
  change inner ℝ (scalarDerivative • parallel time) (scalarDerivative • parallel time) -
      inner ℝ
        (curvatureAt (I := I) cov htor (curve time)
          (radialComparisonField curvature source last curve parallel time)
          velocity velocity)
        (radialComparisonField curvature source last curve parallel time) ≤ _ at hbound
  calc
    inner ℝ (scalarDerivative • parallel time) (scalarDerivative • parallel time) -
        inner ℝ
          (curvatureAt (I := I) cov htor (curve time)
            (radialComparisonField curvature source last curve parallel time)
            velocity velocity)
          (radialComparisonField curvature source last curve parallel time) ≤
      inner ℝ (scalarDerivative • parallel time) (scalarDerivative • parallel time) -
        curvature * inner ℝ
          (radialComparisonField curvature source last curve parallel time)
          (radialComparisonField curvature source last curve parallel time) := hbound
    _ = _ := by
      simp only [radialComparisonField, real_inner_smul_left,
        real_inner_smul_right, scalarDerivative,
        radialComparisonScalar]
      ring

theorem scalarParallel_indexFormIntegrand_le
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (parallel : FieldAlong (I := I) curve) (scalar : ℝ → ℝ)
    (curvature time : ℝ) (hcurve : Continuous curve)
    (hparallel : IsParallelAlong (I := I) (M := M) curve parallel)
    (hscalar : DifferentiableAt ℝ scalar time)
    (hvelocity : ‖curveVelocity (I := I) curve time‖ = 1)
    (hnormal : inner ℝ (parallel time)
      (curveVelocity (I := I) curve time) = 0)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame) :
    indexFormIntegrand (I := I) (M := M) cov htor curve
        (fun current => scalar current • parallel current)
        (fun current => scalar current • parallel current) time ≤
      ((deriv scalar time) ^ 2 - curvature * (scalar time) ^ 2) *
        inner ℝ (parallel time) (parallel time) := by
  let velocity := curveVelocity (I := I) curve time
  let field : FieldAlong (I := I) curve := fun current =>
    scalar current • parallel current
  have hparallelAt := hparallel time (Set.mem_univ time)
  have hparallelCoordinate := (fieldAlongDifferentiableAt_iff_inChart
    (I := I) (curve time) curve parallel time hcurve
      (mem_extChartAt_source (curve time)) hparallelAt.1).mp hparallelAt.2.1
  have hderivative : covariantDerivativeAlong (I := I) (M := M) curve field time =
      deriv scalar time • parallel time := by
    dsimp only [field]
    rw [covariantDerivativeAlong_smul
      (I := I) (M := M) curve parallel scalar time hcurve.continuousAt
        hparallelCoordinate hscalar]
    rw [hparallelAt.2.2, smul_zero, add_zero]
  have hfieldNormal : inner ℝ (field time) velocity = 0 := by
    dsimp only [field, velocity]
    rw [real_inner_smul_left, hnormal, mul_zero]
  have hcurvaturePair := curvature_pair_ge_of_le_sectionalCurvature
    (I := I) (M := M) cov htor curvature hsectional (curve time)
      (field time) velocity hvelocity hfieldNormal
  unfold indexFormIntegrand
  rw [hderivative]
  have hbound := sub_le_sub_left hcurvaturePair
    (inner ℝ (deriv scalar time • parallel time)
      (deriv scalar time • parallel time))
  change inner ℝ (deriv scalar time • parallel time)
      (deriv scalar time • parallel time) -
        inner ℝ
          (curvatureAt (I := I) cov htor (curve time)
            (field time) velocity velocity)
          (field time) ≤ _ at hbound
  calc
    inner ℝ (deriv scalar time • parallel time)
          (deriv scalar time • parallel time) -
        inner ℝ
          (curvatureAt (I := I) cov htor (curve time)
            (field time) velocity velocity)
          (field time) ≤
      inner ℝ (deriv scalar time • parallel time)
          (deriv scalar time • parallel time) -
        curvature * inner ℝ (field time) (field time) := hbound
    _ = _ := by
      dsimp only [field]
      simp only [real_inner_smul_left, real_inner_smul_right]
      ring

noncomputable def bonnetSineCurvature (source last : ℝ) : ℝ :=
  (Real.pi / (last - source)) ^ 2

noncomputable def bonnetSineScalar (source last time : ℝ) : ℝ :=
  sn (bonnetSineCurvature source last) (time - source)

noncomputable def bonnetSineField
    (source last : ℝ) (curve : ℝ → M)
    (parallel : FieldAlong (I := I) curve) : FieldAlong (I := I) curve :=
  fun time => bonnetSineScalar source last time • parallel time

theorem bonnetSineCurvature_pos {source last : ℝ} (hsourceLast : source < last) :
    0 < bonnetSineCurvature source last := by
  unfold bonnetSineCurvature
  positivity

theorem sqrt_bonnetSineCurvature {source last : ℝ}
    (hsourceLast : source < last) :
    Real.sqrt (bonnetSineCurvature source last) =
      Real.pi / (last - source) := by
  unfold bonnetSineCurvature
  rw [Real.sqrt_sq (by positivity)]

theorem bonnetSineScalar_source (source last : ℝ) :
    bonnetSineScalar source last source = 0 := by
  simp [bonnetSineScalar]

theorem bonnetSineScalar_last {source last : ℝ} (hsourceLast : source < last) :
    bonnetSineScalar source last last = 0 := by
  rw [bonnetSineScalar, sn_of_pos (bonnetSineCurvature_pos hsourceLast),
    sqrt_bonnetSineCurvature hsourceLast]
  have hduration : last - source ≠ 0 := ne_of_gt (sub_pos.mpr hsourceLast)
  rw [show Real.pi / (last - source) * (last - source) = Real.pi by field_simp]
  simp

theorem bonnetSineScalar_midpoint_pos {source last : ℝ}
    (hsourceLast : source < last) :
    0 < bonnetSineScalar source last ((source + last) / 2) := by
  rw [bonnetSineScalar, sn_of_pos (bonnetSineCurvature_pos hsourceLast),
    sqrt_bonnetSineCurvature hsourceLast]
  have hduration : last - source ≠ 0 := ne_of_gt (sub_pos.mpr hsourceLast)
  have hangle : Real.pi / (last - source) * ((source + last) / 2 - source) =
      Real.pi / 2 := by
    field_simp
    ring
  rw [hangle, Real.sin_pi_div_two]
  positivity

theorem hasDerivAt_bonnetSineScalar {source last : ℝ}
    (hsourceLast : source < last) (time : ℝ) :
    HasDerivAt (bonnetSineScalar source last)
      (deriv (sn (bonnetSineCurvature source last)) (time - source)) time := by
  exact hasDerivAt_sn_sub_source (bonnetSineCurvature_pos hsourceLast) source time

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem bonnetSineField_source (source last : ℝ) (curve : ℝ → M)
    (parallel : FieldAlong (I := I) curve) :
    bonnetSineField (I := I) source last curve parallel source = 0 := by
  rw [bonnetSineField, bonnetSineScalar_source, zero_smul]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem bonnetSineField_last {source last : ℝ} (hsourceLast : source < last)
    (curve : ℝ → M) (parallel : FieldAlong (I := I) curve) :
    bonnetSineField (I := I) source last curve parallel last = 0 := by
  rw [bonnetSineField, bonnetSineScalar_last hsourceLast, zero_smul]

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem covariantDerivativeAlong_bonnetSineField
    (curve : ℝ → M) (parallel : FieldAlong (I := I) curve)
    {source last : ℝ} (hsourceLast : source < last) (time : ℝ)
    (hcurve : Continuous curve)
    (hparallel : IsParallelAlong (I := I) (M := M) curve parallel) :
    covariantDerivativeAlong (I := I) (M := M) curve
        (bonnetSineField (I := I) source last curve parallel) time =
      deriv (sn (bonnetSineCurvature source last)) (time - source) •
        parallel time := by
  have hparallelAt := hparallel time (Set.mem_univ time)
  change covariantDerivativeAlong (I := I) (M := M) curve
    (fun current => bonnetSineScalar source last current • parallel current) time = _
  rw [covariantDerivativeAlong_smul
    (I := I) (M := M) curve parallel (bonnetSineScalar source last) time
      hcurve.continuousAt]
  · rw [(hasDerivAt_bonnetSineScalar hsourceLast time).deriv,
      hparallelAt.2.2, smul_zero, add_zero]
  · exact (fieldAlongDifferentiableAt_iff_inChart
      (I := I) (curve time) curve parallel time hcurve
        (mem_extChartAt_source (curve time)) hparallelAt.1).mp hparallelAt.2.1
  · exact (hasDerivAt_bonnetSineScalar hsourceLast time).differentiableAt

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem bonnetSineField_twiceDifferentiableAt
    (curve : ℝ → M) (parallel : FieldAlong (I := I) curve)
    {source last : ℝ} (hsourceLast : source < last) (time : ℝ)
    (hcurve : Continuous curve)
    (hparallel : IsParallelAlong (I := I) (M := M) curve parallel) :
    FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve
      (bonnetSineField (I := I) source last curve parallel) time := by
  have hparallelAt := hparallel time (Set.mem_univ time)
  have hfirst : FieldAlongDifferentiableAt (I := I) curve
      (bonnetSineField (I := I) source last curve parallel) time := by
    exact fieldAlongDifferentiableAt_smul
      (I := I) curve parallel (bonnetSineScalar source last) time hcurve
        hparallelAt.1 hparallelAt.2.1
        (hasDerivAt_bonnetSineScalar hsourceLast time).differentiableAt
  refine ⟨hfirst, ?_⟩
  let derivativeScalar : ℝ → ℝ := fun current =>
    deriv (sn (bonnetSineCurvature source last)) (current - source)
  have hderivativeEq :
      (fun current => covariantDerivativeAlong (I := I) (M := M) curve
        (bonnetSineField (I := I) source last curve parallel) current) =
      (fun current => derivativeScalar current • parallel current) := by
    funext current
    exact covariantDerivativeAlong_bonnetSineField
      (I := I) (M := M) curve parallel hsourceLast current hcurve hparallel
  rw [hderivativeEq]
  exact fieldAlongDifferentiableAt_smul
    (I := I) curve parallel derivativeScalar time hcurve hparallelAt.1
      hparallelAt.2.1
      (hasDerivAt_deriv_sn_sub_source
        (bonnetSineCurvature_pos hsourceLast) source time).differentiableAt

theorem bonnetSineField_indexFormIntegrable
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (parallel : FieldAlong (I := I) curve)
    {source last : ℝ} (hsourceLast : source < last)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc source last, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hvelocity : ∀ time ∈ Icc source last,
      FieldAlongDifferentiableAt (I := I) curve
        (curveVelocity (I := I) curve) time)
    (hparallel : IsParallelAlong (I := I) (M := M) curve parallel) :
    IndexFormIntegrable (I := I) (M := M) cov htor curve source last
      (bonnetSineField (I := I) source last curve parallel)
      (bonnetSineField (I := I) source last curve parallel) := by
  apply indexFormIntegrable_of_twiceDifferentiable
    (I := I) (M := M) cov htor hmet curve
      (bonnetSineField (I := I) source last curve parallel)
      (bonnetSineField (I := I) source last curve parallel)
      hsourceLast.le hcurve hposition hvelocity
  · intro time _
    exact bonnetSineField_twiceDifferentiableAt
      (I := I) (M := M) curve parallel hsourceLast time hcurve hparallel
  · intro time _
    exact bonnetSineField_twiceDifferentiableAt
      (I := I) (M := M) curve parallel hsourceLast time hcurve hparallel

theorem bonnetSineField_indexForm_le_modelGap
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (parallel : FieldAlong (I := I) curve)
    {curvature source last : ℝ} (hsourceLast : source < last)
    (hcurve : Continuous curve)
    (hparallel : IsParallelAlong (I := I) (M := M) curve parallel)
    (hvelocity : ∀ time ∈ Icc source last,
      ‖curveVelocity (I := I) curve time‖ = 1)
    (hnormal : ∀ time ∈ Icc source last,
      inner ℝ (parallel time) (curveVelocity (I := I) curve time) = 0)
    (hparallelUnit : ∀ time ∈ Icc source last,
      inner ℝ (parallel time) (parallel time) = 1)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (hintegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last
        (bonnetSineField (I := I) source last curve parallel)
        (bonnetSineField (I := I) source last curve parallel)) :
    indexForm (I := I) (M := M) cov htor curve source last
        (bonnetSineField (I := I) source last curve parallel)
        (bonnetSineField (I := I) source last curve parallel) ≤
      -(curvature - bonnetSineCurvature source last) *
        ∫ time in source..last,
          (sn (bonnetSineCurvature source last) (time - source)) ^ 2 := by
  let model := bonnetSineCurvature source last
  let scalar := bonnetSineScalar source last
  let field : FieldAlong (I := I) curve :=
    bonnetSineField (I := I) source last curve parallel
  let modelDensity : ℝ → ℝ := fun time =>
    (deriv (sn model) (time - source)) ^ 2 -
      model * (sn model (time - source)) ^ 2
  let squareDensity : ℝ → ℝ := fun time =>
    (sn model (time - source)) ^ 2
  let density : ℝ → ℝ := fun time =>
    modelDensity time - (curvature - model) * squareDensity time
  have hmodelPos : 0 < model := bonnetSineCurvature_pos hsourceLast
  have hmodelDerivative (time : ℝ) :
      HasDerivAt (fun current => sn model (current - source))
        (deriv (sn model) (time - source)) time :=
    hasDerivAt_sn_sub_source hmodelPos source time
  have hmodelDerivativeDerivative (time : ℝ) :
      HasDerivAt (fun current => deriv (sn model) (current - source))
        (-model * sn model (time - source)) time :=
    hasDerivAt_deriv_sn_sub_source hmodelPos source time
  have hmodelDensityContinuous : Continuous modelDensity := by
    rw [continuous_iff_continuousAt]
    intro time
    exact ((hmodelDerivativeDerivative time).continuousAt.pow 2).sub
      (continuousAt_const.mul ((hmodelDerivative time).continuousAt.pow 2))
  have hsquareContinuous : Continuous squareDensity := by
    rw [continuous_iff_continuousAt]
    intro time
    exact (hmodelDerivative time).continuousAt.pow 2
  have hdensityContinuous : Continuous density :=
    hmodelDensityContinuous.sub (continuous_const.mul hsquareContinuous)
  have hmodelIntegrable : IntervalIntegrable modelDensity volume source last :=
    hmodelDensityContinuous.intervalIntegrable source last
  have hsquareIntegrable : IntervalIntegrable squareDensity volume source last :=
    hsquareContinuous.intervalIntegrable source last
  have hdensityIntegrable : IntervalIntegrable density volume source last :=
    hdensityContinuous.intervalIntegrable source last
  have hmodelIntegral : (∫ time in source..last, modelDensity time) = 0 := by
    have hidentity := integral_modelIndexDensity hmodelPos hsourceLast.le
    change (∫ time in source..last, modelDensity time) = _ at hidentity
    rw [show sn model (last - source) = 0 by
      change bonnetSineScalar source last last = 0
      exact bonnetSineScalar_last hsourceLast] at hidentity
    simpa only [zero_mul, sub_self] using hidentity
  have hdensityIntegral :
      (∫ time in source..last, density time) =
        -(curvature - model) *
          ∫ time in source..last, squareDensity time := by
    rw [show density = fun time => modelDensity time -
        (curvature - model) * squareDensity time by rfl,
      intervalIntegral.integral_sub hmodelIntegrable
        (hsquareIntegrable.const_mul (curvature - model)),
      intervalIntegral.integral_const_mul, hmodelIntegral]
    ring
  have hpointwise (time : ℝ) (htime : time ∈ Icc source last) :
      indexFormIntegrand (I := I) (M := M) cov htor curve field field time ≤
        density time := by
    have hbound := scalarParallel_indexFormIntegrand_le
      (I := I) (M := M) cov htor curve parallel scalar curvature time hcurve
        hparallel (hasDerivAt_bonnetSineScalar hsourceLast time).differentiableAt
        (hvelocity time htime) (hnormal time htime) hsectional
    rw [hparallelUnit time htime] at hbound
    have hbound' : indexFormIntegrand (I := I) (M := M) cov htor curve field field time ≤
        ((deriv scalar time) ^ 2 - curvature * (scalar time) ^ 2) := by
      change indexFormIntegrand (I := I) (M := M) cov htor curve
        (fun current => scalar current • parallel current)
        (fun current => scalar current • parallel current) time ≤ _
      simpa only [mul_one] using hbound
    have hderivative : deriv scalar time = deriv (sn model) (time - source) := by
      exact (hasDerivAt_bonnetSineScalar hsourceLast time).deriv
    rw [hderivative] at hbound'
    change _ ≤ modelDensity time - (curvature - model) * squareDensity time
    dsimp only [scalar, model, bonnetSineScalar, modelDensity, squareDensity] at hbound' ⊢
    nlinarith
  have hbound := intervalIntegral.integral_mono_on hsourceLast.le
    hintegrable hdensityIntegrable hpointwise
  calc
    indexForm (I := I) (M := M) cov htor curve source last field field ≤
        ∫ time in source..last, density time := by
      simpa only [indexForm] using hbound
    _ = -(curvature - model) *
        ∫ time in source..last, squareDensity time := hdensityIntegral
    _ = -(curvature - bonnetSineCurvature source last) *
        ∫ time in source..last,
          (sn (bonnetSineCurvature source last) (time - source)) ^ 2 := rfl

theorem bonnetSineField_indexForm_neg
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (parallel : FieldAlong (I := I) curve)
    {curvature source last : ℝ} (hsourceLast : source < last)
    (hmodelCurvature : bonnetSineCurvature source last < curvature)
    (hcurve : Continuous curve)
    (hparallel : IsParallelAlong (I := I) (M := M) curve parallel)
    (hvelocity : ∀ time ∈ Icc source last,
      ‖curveVelocity (I := I) curve time‖ = 1)
    (hnormal : ∀ time ∈ Icc source last,
      inner ℝ (parallel time) (curveVelocity (I := I) curve time) = 0)
    (hparallelUnit : ∀ time ∈ Icc source last,
      inner ℝ (parallel time) (parallel time) = 1)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (hintegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last
        (bonnetSineField (I := I) source last curve parallel)
        (bonnetSineField (I := I) source last curve parallel)) :
    indexForm (I := I) (M := M) cov htor curve source last
        (bonnetSineField (I := I) source last curve parallel)
        (bonnetSineField (I := I) source last curve parallel) < 0 := by
  have hbound :=
    bonnetSineField_indexForm_le_modelGap
      (I := I) (M := M) cov htor curve parallel hsourceLast
        hcurve hparallel hvelocity hnormal hparallelUnit hsectional hintegrable
  have hsquareContinuous : Continuous (fun time =>
      (sn (bonnetSineCurvature source last) (time - source)) ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro time
    exact
      ((hasDerivAt_sn_sub_source
        (bonnetSineCurvature_pos hsourceLast) source time).continuousAt.pow 2)
  have hsquarePositive :
      0 < ∫ time in source..last,
        (sn (bonnetSineCurvature source last) (time - source)) ^ 2 := by
    apply intervalIntegral.integral_pos hsourceLast
      hsquareContinuous.continuousOn
    · intro time _
      exact sq_nonneg _
    · refine ⟨(source + last) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      change 0 < (bonnetSineScalar source last ((source + last) / 2)) ^ 2
      exact sq_pos_of_pos (bonnetSineScalar_midpoint_pos hsourceLast)
  have hgap :
      0 < curvature - bonnetSineCurvature source last :=
    sub_pos.mpr hmodelCurvature
  exact hbound.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos hgap)
    hsquarePositive)

theorem radialComparison_indexForm_le_modelBoundary
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (parallel : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {source last : ℝ} (hsourceLast : source ≤ last)
    (hcurve : Continuous curve)
    (hparallel : IsParallelAlong (I := I) (M := M) curve parallel)
    (hvelocity : ∀ time ∈ Icc source last,
      ‖curveVelocity (I := I) curve time‖ = 1)
    (hnormal : ∀ time ∈ Icc source last,
      inner ℝ (parallel time) (curveVelocity (I := I) curve time) = 0)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (hinner : ∀ time ∈ Icc source last,
      inner ℝ (parallel time) (parallel time) =
        inner ℝ (parallel last) (parallel last))
    (hmodel : sn curvature (last - source) ≠ 0)
    (hintegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last
        (radialComparisonField curvature source last curve parallel)
        (radialComparisonField curvature source last curve parallel)) :
    indexForm (I := I) (M := M) cov htor curve source last
        (radialComparisonField curvature source last curve parallel)
        (radialComparisonField curvature source last curve parallel) ≤
      deriv (sn curvature) (last - source) /
          sn curvature (last - source) *
        inner ℝ (parallel last) (parallel last) := by
  let density : ℝ → ℝ := fun time =>
    ((deriv (sn curvature) (time - source)) ^ 2 -
        curvature * (sn curvature (time - source)) ^ 2) /
      (sn curvature (last - source)) ^ 2 *
        inner ℝ (parallel last) (parallel last)
  have hdensityContinuous : Continuous density := by
    rw [continuous_iff_continuousAt]
    intro time
    have hsn := (hasDerivAt_sn_sub_source hcurvature source time).continuousAt
    have hsnDerivative :=
      (hasDerivAt_deriv_sn_sub_source hcurvature source time).continuousAt
    exact (((hsnDerivative.pow 2).sub
      (continuousAt_const.mul (hsn.pow 2))).div_const _).mul continuousAt_const
  have hdensityIntegrable : IntervalIntegrable density volume source last :=
    hdensityContinuous.intervalIntegrable source last
  have hpointwise (time : ℝ) (htime : time ∈ Icc source last) :
      indexFormIntegrand (I := I) (M := M) cov htor curve
          (radialComparisonField curvature source last curve parallel)
          (radialComparisonField curvature source last curve parallel) time ≤
        density time := by
    change _ ≤
      ((deriv (sn curvature) (time - source)) ^ 2 -
          curvature * (sn curvature (time - source)) ^ 2) /
        (sn curvature (last - source)) ^ 2 *
          inner ℝ (parallel last) (parallel last)
    rw [← hinner time htime]
    exact radialComparison_indexFormIntegrand_le
      (I := I) (M := M) cov htor curve parallel hcurvature source last time
        hcurve hparallel (hvelocity time htime) (hnormal time htime) hsectional
  have hintegral := intervalIntegral.integral_mono_on hsourceLast
    hintegrable hdensityIntegrable hpointwise
  have hdensityIntegral : (∫ time in source..last, density time) =
      deriv (sn curvature) (last - source) /
          sn curvature (last - source) *
        inner ℝ (parallel last) (parallel last) := by
    rw [show density = fun time =>
        (((sn curvature (last - source)) ^ 2)⁻¹ *
          inner ℝ (parallel last) (parallel last)) *
        ((deriv (sn curvature) (time - source)) ^ 2 -
          curvature * (sn curvature (time - source)) ^ 2) by
      funext time
      simp only [density]
      ring]
    rw [intervalIntegral.integral_const_mul,
      integral_modelIndexDensity hcurvature hsourceLast]
    field_simp
  rw [hdensityIntegral] at hintegral
  simpa only [indexForm] using hintegral

structure AdmissibleNormalJacobiOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (field : FieldAlong (I := I) curve) (source last : ℝ) : Prop where
  source_lt_last : source < last
  geodesic : IsGlobalGeodesic (I := I) (M := M) curve
  curve_continuous : Continuous curve
  position_regular : ∀ time, ContDiffAt ℝ 2
    (curveCoordinate (I := I) (curve time) curve) time
  jacobi : IsJacobiFieldOn
    (I := I) (M := M) cov htor curve field (Icc source last)
  jacobi_global : IsJacobiField
    (I := I) (M := M) cov htor curve field
  source_zero : field source = 0
  normal : ∀ time ∈ Icc source last,
    inner ℝ (field time) (curveVelocity (I := I) curve time) = 0
  velocity_parallel : IsParallelAlong (I := I) (M := M) curve
    (curveVelocity (I := I) curve)

theorem AdmissibleNormalJacobiOn.self_integrable
    {cov : CovariantDerivative I E (TangentSpace I (M := M))}
    [ContMDiffCovariantDerivative cov ∞]
    {htor : cov.torsion = 0} {curve : ℝ → M}
    {field : FieldAlong (I := I) curve} {source last : ℝ}
    (data : AdmissibleNormalJacobiOn
      (I := I) (M := M) cov htor curve field source last)
    (hmet : IsMetricCompatible cov) :
    IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last field field := by
  exact indexFormIntegrable_of_twiceDifferentiable
    (I := I) (M := M) cov htor hmet curve field field data.source_lt_last.le
      data.curve_continuous (fun time _ => data.position_regular time)
      (fun time _ => (data.velocity_parallel time (Set.mem_univ time)).2.1)
      (fun time htime => (data.jacobi.2 time htime).1)
      (fun time htime => (data.jacobi.2 time htime).1)

structure AdmissibleJacobiComparisonBeforeConjugate
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (variation jacobi difference : FieldAlong (I := I) curve)
    (source last : ℝ) (times : Set ℝ)
    (normalJacobi : AdmissibleNormalJacobiOn
      (I := I) (M := M) cov htor curve jacobi source last) : Prop where
  times_open : IsOpen times
  no_conjugate : HasNoConjugateTimesOn
    (I := I) (M := M) cov htor curve source times
  interval_times : Ioc source last ⊆ times
  variation_eq : variation = fun time => jacobi time + difference time
  difference_source : difference source = 0
  difference_last : difference last = 0
  difference_regular : ∀ time,
    FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve difference time

set_option maxHeartbeats 1000000 in
theorem admissibleJacobi_minimizes_before_conjugate
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (variation jacobi difference : FieldAlong (I := I) curve)
    (source last : ℝ) (times : Set ℝ)
    (normalJacobi : AdmissibleNormalJacobiOn
      (I := I) (M := M) cov htor curve jacobi source last)
    (comparison : AdmissibleJacobiComparisonBeforeConjugate
      (I := I) (M := M) cov htor hmet curve variation jacobi difference
        source last times normalJacobi) :
    indexForm (I := I) (M := M) cov htor curve source last jacobi jacobi ≤
      indexForm (I := I) (M := M) cov htor curve source last variation variation := by
  have hvelocity (time : ℝ) (htime : time ∈ Icc source last) :
      FieldAlongDifferentiableAt (I := I) curve
        (curveVelocity (I := I) curve) time :=
    (normalJacobi.velocity_parallel time (Set.mem_univ time)).2.1
  have hjacobiTwice (time : ℝ) (htime : time ∈ Icc source last) :
      FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve jacobi time :=
    (normalJacobi.jacobi.2 time htime).1
  have hself : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last jacobi jacobi :=
    indexFormIntegrable_of_twiceDifferentiable
      (I := I) (M := M) cov htor hmet curve jacobi jacobi
        normalJacobi.source_lt_last.le normalJacobi.curve_continuous
        (fun time _ => normalJacobi.position_regular time) hvelocity
        hjacobiTwice hjacobiTwice
  have hjacobiDifference : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last jacobi difference :=
    indexFormIntegrable_of_twiceDifferentiable
      (I := I) (M := M) cov htor hmet curve jacobi difference
        normalJacobi.source_lt_last.le normalJacobi.curve_continuous
        (fun time _ => normalJacobi.position_regular time) hvelocity
        hjacobiTwice (fun time _ => comparison.difference_regular time)
  have hdifferenceJacobi : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last difference jacobi :=
    indexFormIntegrable_of_twiceDifferentiable
      (I := I) (M := M) cov htor hmet curve difference jacobi
        normalJacobi.source_lt_last.le normalJacobi.curve_continuous
        (fun time _ => normalJacobi.position_regular time) hvelocity
        (fun time _ => comparison.difference_regular time) hjacobiTwice
  have hdifferenceDifference : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last difference difference :=
    indexFormIntegrable_of_twiceDifferentiable
      (I := I) (M := M) cov htor hmet curve difference difference
        normalJacobi.source_lt_last.le normalJacobi.curve_continuous
        (fun time _ => normalJacobi.position_regular time) hvelocity
        (fun time _ => comparison.difference_regular time)
        (fun time _ => comparison.difference_regular time)
  let hinjective :=
    (hasNoConjugateTimesOn_iff_isZeroInitialJacobiEndpointInjectiveOn
      (I := I) (M := M) cov htor hmet curve source times
        normalJacobi.geodesic normalJacobi.curve_continuous
        normalJacobi.position_regular).mp comparison.no_conjugate
  have hcoordinateSquare : ∀ first ∈ Ioc source last, IntervalIntegrable
      (fun time => inner ℝ
        (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
          (zeroInitialJacobiBasisField
            (I := I) (M := M) cov htor hmet curve source
              normalJacobi.curve_continuous normalJacobi.position_regular)
          (zeroInitialJacobiCoordinatesOn
            (I := I) (M := M) cov htor hmet curve source times
              normalJacobi.curve_continuous normalJacobi.position_regular
              hinjective difference) time)
        (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
          (zeroInitialJacobiBasisField
            (I := I) (M := M) cov htor hmet curve source
              normalJacobi.curve_continuous normalJacobi.position_regular)
          (zeroInitialJacobiCoordinatesOn
            (I := I) (M := M) cov htor hmet curve source times
              normalJacobi.curve_continuous normalJacobi.position_regular
              hinjective difference) time)) volume first last := by
    intro first hfirst
    exact zeroInitialJacobiCoefficientDerivative_square_intervalIntegrable
      (I := I) (M := M) cov htor hmet curve source normalJacobi.geodesic
        normalJacobi.curve_continuous normalJacobi.position_regular times
        comparison.times_open hinjective difference comparison.difference_regular
        hfirst.2
        (fun time htime => comparison.interval_times
          ⟨hfirst.1.trans_le htime.1, htime.2⟩)
        (fun _ htime => hfirst.1.trans_le htime.1)
  exact indexForm_jacobi_minimizes_before_conjugate
    (I := I) (M := M) cov htor hmet curve variation jacobi difference
      normalJacobi.source_lt_last comparison.variation_eq comparison.difference_source
      comparison.difference_last normalJacobi.geodesic normalJacobi.curve_continuous
      normalJacobi.position_regular times comparison.times_open comparison.no_conjugate
      comparison.interval_times (fun time _ => (comparison.difference_regular time).1)
      normalJacobi.jacobi hself hjacobiDifference hdifferenceJacobi
      hdifferenceDifference hcoordinateSquare

theorem indexFormIntegrable_add_left
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (firstField secondField fixedField : FieldAlong (I := I) curve)
    (first last : ℝ) (hcurve : Continuous curve)
    (hcurveDifferentiable : ∀ time ∈ uIcc first last,
      CurveDifferentiableAt (I := I) curve time)
    (hfirst : ∀ time ∈ uIcc first last,
      FieldAlongDifferentiableAt (I := I) curve firstField time)
    (hsecond : ∀ time ∈ uIcc first last,
      FieldAlongDifferentiableAt (I := I) curve secondField time)
    (hfirstIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last firstField fixedField)
    (hsecondIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last secondField fixedField) :
    IndexFormIntegrable (I := I) (M := M) cov htor curve first last
      (fun time => firstField time + secondField time) fixedField := by
  unfold IndexFormIntegrable at *
  apply (hfirstIntegrable.add hsecondIntegrable).congr
  intro time htime
  exact (indexFormIntegrand_add_left
    (I := I) (M := M) cov htor curve firstField secondField fixedField time hcurve
      (hcurveDifferentiable time (uIoc_subset_uIcc htime))
      (hfirst time (uIoc_subset_uIcc htime))
      (hsecond time (uIoc_subset_uIcc htime))).symm

theorem indexFormIntegrable_add_right
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (fixedField firstField secondField : FieldAlong (I := I) curve)
    (first last : ℝ) (hcurve : Continuous curve)
    (hcurveDifferentiable : ∀ time ∈ uIcc first last,
      CurveDifferentiableAt (I := I) curve time)
    (hfirst : ∀ time ∈ uIcc first last,
      FieldAlongDifferentiableAt (I := I) curve firstField time)
    (hsecond : ∀ time ∈ uIcc first last,
      FieldAlongDifferentiableAt (I := I) curve secondField time)
    (hfirstIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last fixedField firstField)
    (hsecondIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last fixedField secondField) :
    IndexFormIntegrable (I := I) (M := M) cov htor curve first last fixedField
      (fun time => firstField time + secondField time) := by
  unfold IndexFormIntegrable at *
  apply (hfirstIntegrable.add hsecondIntegrable).congr
  intro time htime
  exact (indexFormIntegrand_add_right
    (I := I) (M := M) cov htor curve fixedField firstField secondField time hcurve
      (hcurveDifferentiable time (uIoc_subset_uIcc htime))
      (hfirst time (uIoc_subset_uIcc htime))
      (hsecond time (uIoc_subset_uIcc htime))).symm

theorem indexFormIntegrable_const_smul_left
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (field fixedField : FieldAlong (I := I) curve) (scalar : ℝ)
    (first last : ℝ) (hcurve : Continuous curve)
    (hcurveDifferentiable : ∀ time ∈ uIcc first last,
      CurveDifferentiableAt (I := I) curve time)
    (hfield : ∀ time ∈ uIcc first last,
      FieldAlongDifferentiableAt (I := I) curve field time)
    (hintegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last field fixedField) :
    IndexFormIntegrable (I := I) (M := M) cov htor curve first last
      (fun time => scalar • field time) fixedField := by
  unfold IndexFormIntegrable at *
  apply (hintegrable.const_mul scalar).congr
  intro time htime
  simpa only [smul_eq_mul] using (indexFormIntegrand_smul_left
    (I := I) (M := M) cov htor curve field fixedField scalar time hcurve
      (hcurveDifferentiable time (uIoc_subset_uIcc htime))
      (hfield time (uIoc_subset_uIcc htime))).symm

theorem indexFormIntegrable_const_smul_right
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (fixedField field : FieldAlong (I := I) curve) (scalar : ℝ)
    (first last : ℝ) (hcurve : Continuous curve)
    (hcurveDifferentiable : ∀ time ∈ uIcc first last,
      CurveDifferentiableAt (I := I) curve time)
    (hfield : ∀ time ∈ uIcc first last,
      FieldAlongDifferentiableAt (I := I) curve field time)
    (hintegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last fixedField field) :
    IndexFormIntegrable (I := I) (M := M) cov htor curve first last fixedField
      (fun time => scalar • field time) := by
  unfold IndexFormIntegrable at *
  apply (hintegrable.const_mul scalar).congr
  intro time htime
  simpa only [smul_eq_mul] using (indexFormIntegrand_smul_right
    (I := I) (M := M) cov htor curve fixedField field scalar time hcurve
      (hcurveDifferentiable time (uIoc_subset_uIcc htime))
      (hfield time (uIoc_subset_uIcc htime))).symm

theorem lowerRauch_logarithmicDerivative
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (jacobi difference parallel : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (source last : ℝ) (times : Set ℝ)
    (normalJacobi : AdmissibleNormalJacobiOn
      (I := I) (M := M) cov htor curve jacobi source last)
    (comparison : AdmissibleJacobiComparisonBeforeConjugate
      (I := I) (M := M) cov htor hmet curve
        (radialComparisonField curvature source last curve parallel)
        jacobi difference source last times normalJacobi)
    (hparallel : IsParallelAlong (I := I) (M := M) curve parallel)
    (hparallelLast : parallel last = jacobi last)
    (hvelocity : ∀ time ∈ Icc source last,
      ‖curveVelocity (I := I) curve time‖ = 1)
    (hnormal : ∀ time ∈ Icc source last,
      inner ℝ (parallel time) (curveVelocity (I := I) curve time) = 0)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (hinner : ∀ time ∈ Icc source last,
      inner ℝ (parallel time) (parallel time) =
        inner ℝ (parallel last) (parallel last))
    (hmodel : sn curvature (last - source) ≠ 0)
    (hvariationIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last
        (radialComparisonField curvature source last curve parallel)
        (radialComparisonField curvature source last curve parallel)) :
    inner ℝ
        (covariantDerivativeAlong (I := I) (M := M) curve jacobi last)
        (jacobi last) ≤
      deriv (sn curvature) (last - source) /
          sn curvature (last - source) *
        inner ℝ (jacobi last) (jacobi last) := by
  have hminimum := admissibleJacobi_minimizes_before_conjugate
    (I := I) (M := M) cov htor hmet curve
      (radialComparisonField curvature source last curve parallel)
      jacobi difference source last times normalJacobi comparison
  have hmodelBound := radialComparison_indexForm_le_modelBoundary
    (I := I) (M := M) cov htor curve parallel hcurvature
      normalJacobi.source_lt_last.le normalJacobi.curve_continuous hparallel
      hvelocity hnormal hsectional hinner hmodel hvariationIntegrable
  have hboundary := indexForm_jacobi_right
    (I := I) (M := M) cov htor hmet curve jacobi jacobi
      normalJacobi.source_lt_last.le normalJacobi.curve_continuous
      (fun time htime =>
        (normalJacobi.position_regular time).differentiableAt (by norm_num))
      (fun time htime => (normalJacobi.jacobi.2 time htime).1.1)
      normalJacobi.jacobi (normalJacobi.self_integrable hmet)
  rw [hboundary, normalJacobi.source_zero, inner_zero_left, sub_zero] at hminimum
  rw [hparallelLast] at hmodelBound
  rw [real_inner_comm
    (covariantDerivativeAlong (I := I) (M := M) curve jacobi last)
    (jacobi last)] at hminimum
  exact hminimum.trans hmodelBound

structure LowerRauchComparisonAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    (curvature source last : ℝ) where
  normalJacobi : AdmissibleNormalJacobiOn
    (I := I) (M := M) cov htor curve jacobi source last
  times : Set ℝ
  difference : FieldAlong (I := I) curve
  parallel : FieldAlong (I := I) curve
  comparison : AdmissibleJacobiComparisonBeforeConjugate
    (I := I) (M := M) cov htor hmet curve
      (radialComparisonField curvature source last curve parallel)
      jacobi difference source last times normalJacobi
  parallel_isParallel : IsParallelAlong (I := I) (M := M) curve parallel
  parallel_last : parallel last = jacobi last
  velocity_unit : ∀ time ∈ Icc source last,
    ‖curveVelocity (I := I) curve time‖ = 1
  parallel_normal : ∀ time ∈ Icc source last,
    inner ℝ (parallel time) (curveVelocity (I := I) curve time) = 0
  parallel_inner : ∀ time ∈ Icc source last,
    inner ℝ (parallel time) (parallel time) =
      inner ℝ (parallel last) (parallel last)
  model_ne : sn curvature (last - source) ≠ 0
  variation_regular : ∀ time,
    FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve
      (radialComparisonField curvature source last curve parallel) time

noncomputable def endpointParallelField
    (curve : ℝ → M) (last : ℝ)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (field : FieldAlong (I := I) curve) : FieldAlong (I := I) curve :=
  parallelTransportField
    (I := I) (M := M) curve last hcurve hfinrank hposition (field last)

noncomputable def canonicalLowerRauchVariation
    (curvature source last : ℝ) (curve : ℝ → M)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (field : FieldAlong (I := I) curve) : FieldAlong (I := I) curve :=
  radialComparisonField curvature source last curve
    (endpointParallelField
      (I := I) (M := M) curve last hcurve hfinrank hposition field)

noncomputable def canonicalLowerRauchDifference
    (curvature source last : ℝ) (curve : ℝ → M)
    (hcurve : Continuous curve) (hfinrank : 0 < Module.finrank ℝ E)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (field : FieldAlong (I := I) curve) : FieldAlong (I := I) curve :=
  fun time =>
    canonicalLowerRauchVariation
        (I := I) (M := M) curvature source last curve hcurve hfinrank hposition field time +
      (-1 : ℝ) • field time

set_option maxHeartbeats 1000000 in
noncomputable def LowerRauchComparisonAt.canonical_of_integrability
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (source last : ℝ)
    (normalJacobi : AdmissibleNormalJacobiOn
      (I := I) (M := M) cov htor curve jacobi source last)
    (hfinrank : 0 < Module.finrank ℝ E)
    (hvelocityParallel : IsParallelAlong (I := I) (M := M) curve
      (curveVelocity (I := I) curve))
    (hvelocityUnit : ∀ time ∈ Icc source last,
      ‖curveVelocity (I := I) curve time‖ = 1)
    (times : Set ℝ) (htimesOpen : IsOpen times)
    (hnoConjugate : HasNoConjugateTimesOn
      (I := I) (M := M) cov htor curve source times)
    (hintervalTimes : Ioc source last ⊆ times)
    (hwindow : last - source < Real.pi / Real.sqrt curvature)
    (hvariationRegular : ∀ time,
      FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve
        (canonicalLowerRauchVariation (I := I) (M := M) curvature source last
          curve normalJacobi.curve_continuous hfinrank
            normalJacobi.position_regular jacobi) time)
    (hdifferenceRegular : ∀ time,
      FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve
        (canonicalLowerRauchDifference (I := I) (M := M) curvature source last
          curve normalJacobi.curve_continuous hfinrank
            normalJacobi.position_regular jacobi) time)
    (hjacobiVariation : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last jacobi
        (canonicalLowerRauchVariation (I := I) (M := M) curvature source last
          curve normalJacobi.curve_continuous hfinrank
            normalJacobi.position_regular jacobi))
    (hvariationJacobi : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last
        (canonicalLowerRauchVariation (I := I) (M := M) curvature source last
          curve normalJacobi.curve_continuous hfinrank
            normalJacobi.position_regular jacobi) jacobi)
    (hvariationVariation : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last
        (canonicalLowerRauchVariation (I := I) (M := M) curvature source last
          curve normalJacobi.curve_continuous hfinrank
            normalJacobi.position_regular jacobi)
        (canonicalLowerRauchVariation (I := I) (M := M) curvature source last
          curve normalJacobi.curve_continuous hfinrank
            normalJacobi.position_regular jacobi))
    (_hcoordinateSquare :
      let hinjective :=
        (hasNoConjugateTimesOn_iff_isZeroInitialJacobiEndpointInjectiveOn
          (I := I) (M := M) cov htor hmet curve source times
            normalJacobi.geodesic normalJacobi.curve_continuous
            normalJacobi.position_regular).mp hnoConjugate
      ∀ first ∈ Ioc source last, IntervalIntegrable
        (fun time => inner ℝ
          (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
            (zeroInitialJacobiBasisField
              (I := I) (M := M) cov htor hmet curve source
                normalJacobi.curve_continuous normalJacobi.position_regular)
            (zeroInitialJacobiCoordinatesOn
              (I := I) (M := M) cov htor hmet curve source times
                normalJacobi.curve_continuous normalJacobi.position_regular
                hinjective
                (canonicalLowerRauchDifference (I := I) (M := M) curvature
                  source last curve normalJacobi.curve_continuous hfinrank
                    normalJacobi.position_regular jacobi)) time)
          (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
            (zeroInitialJacobiBasisField
              (I := I) (M := M) cov htor hmet curve source
                normalJacobi.curve_continuous normalJacobi.position_regular)
            (zeroInitialJacobiCoordinatesOn
              (I := I) (M := M) cov htor hmet curve source times
                normalJacobi.curve_continuous normalJacobi.position_regular
                hinjective
                (canonicalLowerRauchDifference (I := I) (M := M) curvature
                  source last curve normalJacobi.curve_continuous hfinrank
                    normalJacobi.position_regular jacobi)) time)) volume first last) :
    LowerRauchComparisonAt
      (I := I) (M := M) cov htor hmet curve jacobi curvature source last := by
  let parallel := endpointParallelField
    (I := I) (M := M) curve last normalJacobi.curve_continuous hfinrank
      normalJacobi.position_regular jacobi
  let variation := canonicalLowerRauchVariation
    (I := I) (M := M) curvature source last curve normalJacobi.curve_continuous
      hfinrank normalJacobi.position_regular jacobi
  let difference := canonicalLowerRauchDifference
    (I := I) (M := M) curvature source last curve normalJacobi.curve_continuous
      hfinrank normalJacobi.position_regular jacobi
  have hsourceLast := normalJacobi.source_lt_last
  have hmodelPos : 0 < sn curvature (last - source) :=
    sn_pos hcurvature (sub_pos.2 hsourceLast) hwindow
  have hparallel : IsParallelAlong (I := I) (M := M) curve parallel :=
    parallelTransportField_isParallelAlong
      (I := I) (M := M) curve last normalJacobi.curve_continuous hfinrank
        normalJacobi.position_regular (jacobi last)
  have hparallelLast : parallel last = jacobi last := by
    simp only [parallel, endpointParallelField, parallelTransportField_source]
  let velocityTransport := endpointParallelField
    (I := I) (M := M) curve last normalJacobi.curve_continuous hfinrank
      normalJacobi.position_regular (curveVelocity (I := I) curve)
  have hvelocityTransportParallel : IsParallelAlong (I := I) (M := M) curve
      velocityTransport :=
    parallelTransportField_isParallelAlong
      (I := I) (M := M) curve last normalJacobi.curve_continuous hfinrank
        normalJacobi.position_regular (curveVelocity (I := I) curve last)
  have hvelocityTransport : velocityTransport = curveVelocity (I := I) curve := by
    apply parallelFieldAlong_unique
      (I := I) (M := M) curve last normalJacobi.curve_continuous hfinrank
        normalJacobi.position_regular velocityTransport
          (curveVelocity (I := I) curve) hvelocityTransportParallel hvelocityParallel
    simp only [velocityTransport, endpointParallelField, parallelTransportField_source]
  have hparallelNormal (time : ℝ) (htime : time ∈ Icc source last) :
      inner ℝ (parallel time) (curveVelocity (I := I) curve time) = 0 := by
    rw [← congrFun hvelocityTransport time]
    change inner ℝ
      (parallelTransport (I := I) (M := M) curve last time
        normalJacobi.curve_continuous hfinrank normalJacobi.position_regular
          (jacobi last))
      (parallelTransport (I := I) (M := M) curve last time
        normalJacobi.curve_continuous hfinrank normalJacobi.position_regular
          (curveVelocity (I := I) curve last)) = 0
    rw [parallelTransport_inner]
    exact normalJacobi.normal last ⟨hsourceLast.le, le_rfl⟩
  have hparallelInner (time : ℝ) (htime : time ∈ Icc source last) :
      inner ℝ (parallel time) (parallel time) =
        inner ℝ (parallel last) (parallel last) := by
    change inner ℝ
      (parallelTransport (I := I) (M := M) curve last time
        normalJacobi.curve_continuous hfinrank normalJacobi.position_regular
          (jacobi last))
      (parallelTransport (I := I) (M := M) curve last time
        normalJacobi.curve_continuous hfinrank normalJacobi.position_regular
          (jacobi last)) = _
    rw [parallelTransport_inner, hparallelLast]
  have huIcc : uIcc source last = Icc source last :=
    uIcc_of_le hsourceLast.le
  have hcurveDifferentiable (time : ℝ) (htime : time ∈ uIcc source last) :
      CurveDifferentiableAt (I := I) curve time := by
    rw [huIcc] at htime
    exact ⟨normalJacobi.curve_continuous.continuousAt, curve time,
      mem_extChartAt_source (curve time),
      (normalJacobi.position_regular time).differentiableAt (by norm_num)⟩
  have hjacobiDifferentiable (time : ℝ) (htime : time ∈ uIcc source last) :
      FieldAlongDifferentiableAt (I := I) curve jacobi time := by
    rw [huIcc] at htime
    exact (normalJacobi.jacobi.2 time htime).1.1
  have hvariationDifferentiable (time : ℝ) (htime : time ∈ uIcc source last) :
      FieldAlongDifferentiableAt (I := I) curve variation time := by
    have hparallelAt := hparallel time (Set.mem_univ time)
    exact fieldAlongDifferentiableAt_smul
      (I := I) curve parallel (radialComparisonScalar curvature source last)
        time normalJacobi.curve_continuous (hcurveDifferentiable time htime)
          hparallelAt.2.1
          (hasDerivAt_radialComparisonScalar hcurvature source last time).differentiableAt
  have hnegativeJacobiDifferentiable (time : ℝ) (htime : time ∈ uIcc source last) :
      FieldAlongDifferentiableAt (I := I) curve (fun current => (-1 : ℝ) • jacobi current)
        time :=
    fieldAlongDifferentiableAt_const_smul
      (I := I) curve jacobi (-1 : ℝ) time normalJacobi.curve_continuous
        (hcurveDifferentiable time htime) (hjacobiDifferentiable time htime)
  have hdifferenceDifferentiable (time : ℝ) (htime : time ∈ uIcc source last) :
      FieldAlongDifferentiableAt (I := I) curve difference time := by
    exact fieldAlongDifferentiableAt_add
      (I := I) curve variation (fun current => (-1 : ℝ) • jacobi current) time
        normalJacobi.curve_continuous (hcurveDifferentiable time htime)
          (hvariationDifferentiable time htime)
          (hnegativeJacobiDifferentiable time htime)
  have hjacobiDifference : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last jacobi difference := by
    apply indexFormIntegrable_add_right
      (I := I) (M := M) cov htor curve jacobi variation
        (fun time => (-1 : ℝ) • jacobi time) source last
          normalJacobi.curve_continuous hcurveDifferentiable
          hvariationDifferentiable hnegativeJacobiDifferentiable hjacobiVariation
    exact indexFormIntegrable_const_smul_right
      (I := I) (M := M) cov htor curve jacobi jacobi (-1 : ℝ) source last
        normalJacobi.curve_continuous hcurveDifferentiable hjacobiDifferentiable
          (normalJacobi.self_integrable hmet)
  have hdifferenceJacobi : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last difference jacobi := by
    apply indexFormIntegrable_add_left
      (I := I) (M := M) cov htor curve variation
        (fun time => (-1 : ℝ) • jacobi time) jacobi source last
          normalJacobi.curve_continuous hcurveDifferentiable
          hvariationDifferentiable hnegativeJacobiDifferentiable hvariationJacobi
    exact indexFormIntegrable_const_smul_left
      (I := I) (M := M) cov htor curve jacobi jacobi (-1 : ℝ) source last
        normalJacobi.curve_continuous hcurveDifferentiable hjacobiDifferentiable
          (normalJacobi.self_integrable hmet)
  have hvariationDifference : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last variation difference := by
    apply indexFormIntegrable_add_right
      (I := I) (M := M) cov htor curve variation variation
        (fun time => (-1 : ℝ) • jacobi time) source last
          normalJacobi.curve_continuous hcurveDifferentiable
          hvariationDifferentiable hnegativeJacobiDifferentiable hvariationVariation
    exact indexFormIntegrable_const_smul_right
      (I := I) (M := M) cov htor curve variation jacobi (-1 : ℝ) source last
        normalJacobi.curve_continuous hcurveDifferentiable hjacobiDifferentiable
          hvariationJacobi
  have hnegativeJacobiDifference : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last
        (fun time => (-1 : ℝ) • jacobi time) difference :=
    indexFormIntegrable_const_smul_left
      (I := I) (M := M) cov htor curve jacobi difference (-1 : ℝ) source last
        normalJacobi.curve_continuous hcurveDifferentiable hjacobiDifferentiable
          hjacobiDifference
  have hdifferenceDifference : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last difference difference :=
    indexFormIntegrable_add_left
      (I := I) (M := M) cov htor curve variation
        (fun time => (-1 : ℝ) • jacobi time) difference source last
          normalJacobi.curve_continuous hcurveDifferentiable
          hvariationDifferentiable hnegativeJacobiDifferentiable
          hvariationDifference hnegativeJacobiDifference
  refine {
    normalJacobi := normalJacobi
    times := times
    difference := difference
    parallel := parallel
    comparison := {
      times_open := htimesOpen
      no_conjugate := hnoConjugate
      interval_times := hintervalTimes
      variation_eq := ?_
      difference_source := ?_
      difference_last := ?_
      difference_regular := hdifferenceRegular }
    parallel_isParallel := hparallel
    parallel_last := hparallelLast
    velocity_unit := hvelocityUnit
    parallel_normal := hparallelNormal
    parallel_inner := hparallelInner
    model_ne := ne_of_gt hmodelPos
    variation_regular := hvariationRegular }
  · change variation = fun time => jacobi time + difference time
    funext time
    change variation time = jacobi time + (variation time + (-1 : ℝ) • jacobi time)
    module
  · change variation source + (-1 : ℝ) • jacobi source = 0
    rw [normalJacobi.source_zero, smul_zero, add_zero]
    change radialComparisonScalar curvature source last source • parallel source = 0
    rw [radialComparisonScalar_source, zero_smul]
  · change variation last + (-1 : ℝ) • jacobi last = 0
    have hvariationLast : variation last = jacobi last := by
      change radialComparisonScalar curvature source last last • parallel last = jacobi last
      rw [radialComparisonScalar_last curvature source last (ne_of_gt hmodelPos),
        one_smul, hparallelLast]
    rw [hvariationLast]
    module

theorem LowerRauchComparisonAt.logarithmicDerivative
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (source last : ℝ)
    (data : LowerRauchComparisonAt
      (I := I) (M := M) cov htor hmet curve jacobi curvature source last)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame) :
    inner ℝ
        (covariantDerivativeAlong (I := I) (M := M) curve jacobi last)
        (jacobi last) ≤
      deriv (sn curvature) (last - source) /
          sn curvature (last - source) *
        inner ℝ (jacobi last) (jacobi last) := by
  have hvariationIntegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last
        (radialComparisonField curvature source last curve data.parallel)
        (radialComparisonField curvature source last curve data.parallel) :=
    indexFormIntegrable_of_twiceDifferentiable
      (I := I) (M := M) cov htor hmet curve
        (radialComparisonField curvature source last curve data.parallel)
        (radialComparisonField curvature source last curve data.parallel)
        data.normalJacobi.source_lt_last.le data.normalJacobi.curve_continuous
        (fun time _ => data.normalJacobi.position_regular time)
        (fun time _ =>
          (data.normalJacobi.velocity_parallel time (Set.mem_univ time)).2.1)
        (fun time _ => data.variation_regular time)
        (fun time _ => data.variation_regular time)
  exact lowerRauch_logarithmicDerivative
    (I := I) (M := M) cov htor hmet curve jacobi data.difference data.parallel
      hcurvature source last data.times data.normalJacobi data.comparison
      data.parallel_isParallel data.parallel_last data.velocity_unit
      data.parallel_normal hsectional data.parallel_inner data.model_ne
      hvariationIntegrable

noncomputable def rauchRatioSquared
    (curvature source : ℝ) (curve : ℝ → M)
    (field : FieldAlong (I := I) curve) (time : ℝ) : ℝ :=
  inner ℝ (field time) (field time) /
    (sn curvature (time - source)) ^ 2

noncomputable def rauchRatioSquaredDerivative
    (curvature source : ℝ) (curve : ℝ → M)
    (field : FieldAlong (I := I) curve) (time : ℝ) : ℝ :=
  ((2 * inner ℝ
        (covariantDerivativeAlong (I := I) (M := M) curve field time)
        (field time)) *
      (sn curvature (time - source)) ^ 2 -
    inner ℝ (field time) (field time) *
      (2 * sn curvature (time - source) *
        deriv (sn curvature) (time - source))) /
    ((sn curvature (time - source)) ^ 2) ^ 2

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem rauchRatioSquared_hasDerivAt
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (source time : ℝ) (hcurve : Continuous curve)
    (hposition : DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field time)
    (hmodel : sn curvature (time - source) ≠ 0) :
    HasDerivAt (rauchRatioSquared curvature source curve field)
      (rauchRatioSquaredDerivative curvature source curve field time) time := by
  have hinner := fieldAlong_inner_self_hasDerivAt
    (I := I) (M := M) curve field time hcurve hposition hfield
  have hsn := hasDerivAt_sn_sub_source hcurvature source time
  unfold rauchRatioSquared rauchRatioSquaredDerivative
  have hquotient := hinner.div (hsn.pow 2) (pow_ne_zero 2 hmodel)
  have hfunction :
      (fun current => inner ℝ (field current) (field current) /
        (sn curvature (current - source)) ^ 2) =ᶠ[𝓝 time]
      ((fun current => inner ℝ (field current) (field current)) /
        (fun current => sn curvature (current - source)) ^ 2) :=
    Filter.Eventually.of_forall fun current => by
      rw [Pi.div_apply, Pi.pow_apply]
  have hquotient' := hquotient.congr_of_eventuallyEq hfunction
  simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using hquotient'

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem lowerRauch_ratioSquared_antitoneOn
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {source first last : ℝ} (hsourceFirst : source < first)
    (hwindow : last - source < Real.pi / Real.sqrt curvature)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last, DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfield : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve field time)
    (hlogarithmic : ∀ time ∈ Icc first last,
      inner ℝ
          (covariantDerivativeAlong (I := I) (M := M) curve field time)
          (field time) ≤
        deriv (sn curvature) (time - source) /
            sn curvature (time - source) *
          inner ℝ (field time) (field time)) :
    AntitoneOn (rauchRatioSquared curvature source curve field) (Icc first last) := by
  have hmodelPos (time : ℝ) (htime : time ∈ Icc first last) :
      0 < sn curvature (time - source) := by
    apply sn_pos hcurvature
    · linarith [htime.1]
    · linarith [htime.2, hwindow]
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc first last)
  · intro time htime
    exact (rauchRatioSquared_hasDerivAt
      (I := I) (M := M) curve field hcurvature source time hcurve
        (hposition time htime) (hfield time htime)
        (ne_of_gt (hmodelPos time htime))).continuousAt.continuousWithinAt
  · intro time htime
    rw [interior_Icc] at htime
    have htimeClosed : time ∈ Icc first last := ⟨htime.1.le, htime.2.le⟩
    exact (rauchRatioSquared_hasDerivAt
      (I := I) (M := M) curve field hcurvature source time hcurve
        (hposition time htimeClosed) (hfield time htimeClosed)
        (ne_of_gt (hmodelPos time htimeClosed))).hasDerivWithinAt
  · intro time htime
    rw [interior_Icc] at htime
    have htimeClosed : time ∈ Icc first last := ⟨htime.1.le, htime.2.le⟩
    let model := sn curvature (time - source)
    let modelDerivative := deriv (sn curvature) (time - source)
    let fieldNormSq := inner ℝ (field time) (field time)
    let pairing := inner ℝ
      (covariantDerivativeAlong (I := I) (M := M) curve field time) (field time)
    have hmodel : 0 < model := hmodelPos time htimeClosed
    have hscaled : model * pairing ≤ modelDerivative * fieldNormSq := by
      have hlog : pairing ≤ modelDerivative * fieldNormSq / model := by
        calc
          pairing ≤ modelDerivative / model * fieldNormSq := by
            simpa only [model, modelDerivative, fieldNormSq, pairing] using
              hlogarithmic time htimeClosed
          _ = modelDerivative * fieldNormSq / model := by
            field_simp
      simpa only [mul_comm] using (le_div_iff₀ hmodel).mp hlog
    unfold rauchRatioSquaredDerivative
    apply div_nonpos_of_nonpos_of_nonneg
    · change 2 * pairing * model ^ 2 - fieldNormSq * (2 * model * modelDerivative) ≤ 0
      nlinarith
    · positivity

theorem lowerRauch_norm_le
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {source first last : ℝ} (hsourceFirst : source < first)
    (hfirstLast : first ≤ last)
    (hwindow : last - source < Real.pi / Real.sqrt curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (data : ∀ time ∈ Icc first last, LowerRauchComparisonAt
      (I := I) (M := M) cov htor hmet curve jacobi curvature source time) :
    sn curvature (first - source) * ‖jacobi last‖ ≤
      sn curvature (last - source) * ‖jacobi first‖ := by
  let lastData := data last ⟨hfirstLast, le_rfl⟩
  have hlogarithmic (time : ℝ) (htime : time ∈ Icc first last) :=
    (data time htime).logarithmicDerivative
      (I := I) (M := M) cov htor hmet curve jacobi hcurvature source time hsectional
  have hantitone := lowerRauch_ratioSquared_antitoneOn
    (I := I) (M := M) curve jacobi hcurvature hsourceFirst hwindow
      lastData.normalJacobi.curve_continuous
      (fun time htime =>
        (lastData.normalJacobi.position_regular time).differentiableAt (by norm_num))
      (fun time htime => (lastData.normalJacobi.jacobi.2 time
        ⟨hsourceFirst.le.trans htime.1, htime.2⟩).1.1)
      hlogarithmic
  have hratio := hantitone (show first ∈ Icc first last from ⟨le_rfl, hfirstLast⟩)
    (show last ∈ Icc first last from ⟨hfirstLast, le_rfl⟩) hfirstLast
  have hfirstModel : 0 < sn curvature (first - source) := by
    apply sn_pos hcurvature
    · linarith
    · linarith [hfirstLast, hwindow]
  have hlastModel : 0 < sn curvature (last - source) := by
    apply sn_pos hcurvature
    · linarith
    · exact hwindow
  unfold rauchRatioSquared at hratio
  have hcross := (div_le_div_iff₀ (sq_pos_of_pos hlastModel)
    (sq_pos_of_pos hfirstModel)).mp hratio
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcross
  apply (sq_le_sq₀
    (mul_nonneg hfirstModel.le (norm_nonneg _))
    (mul_nonneg hlastModel.le (norm_nonneg _))).mp
  nlinarith

noncomputable def modelLogDerivative
    (curvature source time : ℝ) : ℝ :=
  deriv (sn curvature) (time - source) / sn curvature (time - source)

noncomputable def upperRauchRemainder
    (curvature source : ℝ) (curve : ℝ → M)
    (field : FieldAlong (I := I) curve) : FieldAlong (I := I) curve :=
  fun time =>
    covariantDerivativeAlong (I := I) (M := M) curve field time -
      modelLogDerivative curvature source time • field time

noncomputable def modelLogBoundary
    (curvature source : ℝ) (curve : ℝ → M)
    (field : FieldAlong (I := I) curve) (time : ℝ) : ℝ :=
  modelLogDerivative curvature source time * inner ℝ (field time) (field time)

noncomputable def modelLogBoundaryDerivative
    (curvature source : ℝ) (curve : ℝ → M)
    (field : FieldAlong (I := I) curve) (time : ℝ) : ℝ :=
  (-curvature - (modelLogDerivative curvature source time) ^ 2) *
      inner ℝ (field time) (field time) +
    2 * modelLogDerivative curvature source time *
      inner ℝ
        (covariantDerivativeAlong (I := I) (M := M) curve field time)
        (field time)

theorem modelLogDerivative_hasDerivAt
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (source time : ℝ) (hmodel : sn curvature (time - source) ≠ 0) :
    HasDerivAt (modelLogDerivative curvature source)
      (-curvature - (modelLogDerivative curvature source time) ^ 2) time := by
  have hnumerator := hasDerivAt_deriv_sn_sub_source hcurvature source time
  have hdenominator := hasDerivAt_sn_sub_source hcurvature source time
  unfold modelLogDerivative
  have hquotient := hnumerator.div hdenominator hmodel
  apply hquotient.congr_deriv
  field_simp

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem modelLogBoundary_hasDerivAt
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (source time : ℝ) (hcurve : Continuous curve)
    (hposition : DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field time)
    (hmodel : sn curvature (time - source) ≠ 0) :
    HasDerivAt (modelLogBoundary curvature source curve field)
      (modelLogBoundaryDerivative curvature source curve field time) time := by
  have hlog := modelLogDerivative_hasDerivAt hcurvature source time hmodel
  have hinner := fieldAlong_inner_self_hasDerivAt
    (I := I) (M := M) curve field time hcurve hposition hfield
  unfold modelLogBoundary modelLogBoundaryDerivative
  apply (hlog.mul hinner).congr_deriv
  ring

omit [I.Boundaryless] in
theorem upperRauch_indexFormIntegrand_ge
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (field : FieldAlong (I := I) curve)
    (curvature : ℝ)
    (source time : ℝ)
    (hvelocity : ‖curveVelocity (I := I) curve time‖ = 1)
    (hnormal : inner ℝ (field time)
      (curveVelocity (I := I) curve time) = 0)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      sectionalCurvature (I := I) cov htor frame ≤ curvature) :
    inner ℝ (upperRauchRemainder curvature source curve field time)
        (upperRauchRemainder curvature source curve field time) +
      modelLogBoundaryDerivative curvature source curve field time ≤
    indexFormIntegrand (I := I) (M := M) cov htor curve field field time := by
  let velocity := curveVelocity (I := I) curve time
  let derivative :=
    covariantDerivativeAlong (I := I) (M := M) curve field time
  let fieldNormSq := inner ℝ (field time) (field time)
  have hcurvaturePair := curvature_pair_le_of_sectionalCurvature_le
    (I := I) (M := M) cov htor curvature hsectional (curve time)
      (field time) velocity hvelocity hnormal
  have hbound := sub_le_sub_left hcurvaturePair (inner ℝ derivative derivative)
  change inner ℝ derivative derivative - curvature * fieldNormSq ≤
    inner ℝ derivative derivative -
      inner ℝ
        (curvatureAt (I := I) cov htor (curve time) (field time) velocity velocity)
        (field time) at hbound
  calc
    inner ℝ (upperRauchRemainder curvature source curve field time)
          (upperRauchRemainder curvature source curve field time) +
        modelLogBoundaryDerivative curvature source curve field time =
      inner ℝ derivative derivative - curvature * fieldNormSq := by
        simp only [upperRauchRemainder, modelLogBoundaryDerivative,
          inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, derivative, fieldNormSq]
        rw [real_inner_comm (field time) derivative]
        ring
    _ ≤ inner ℝ derivative derivative -
        inner ℝ
          (curvatureAt (I := I) cov htor (curve time) (field time) velocity velocity)
          (field time) := hbound
    _ = indexFormIntegrand (I := I) (M := M) cov htor curve field field time := rfl

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem modelLogBoundary_tendsto_zero
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature) (source : ℝ)
    (hcurve : Continuous curve)
    (hposition : DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve source) curve) source)
    (hfield : FieldAlongDifferentiableAt (I := I) curve field source)
    (hfieldSource : field source = 0) :
    Filter.Tendsto (modelLogBoundary curvature source curve field)
      (𝓝[>] source) (𝓝 0) := by
  let squareNorm : ℝ → ℝ := fun time => inner ℝ (field time) (field time)
  let model : ℝ → ℝ := fun time => sn curvature (time - source)
  have hsquareNormSource : squareNorm source = 0 := by
    simp only [squareNorm, hfieldSource, inner_zero_left]
  have hmodelSource : model source = 0 := by
    simp only [model, sub_self, sn_zero]
  have hsquareNormDerivative : HasDerivAt squareNorm 0 source := by
    have hderivative := fieldAlong_inner_self_hasDerivAt
      (I := I) (M := M) curve field source hcurve hposition hfield
    simpa only [squareNorm, hfieldSource, inner_zero_right, mul_zero] using hderivative
  have hmodelDerivative : HasDerivAt model 1 source := by
    have hderivative := hasDerivAt_sn_sub_source hcurvature source source
    simpa only [model, sub_self, deriv_sn_at_zero] using hderivative
  have hsquareNormSlope : Filter.Tendsto (slope squareNorm source)
      (𝓝[>] source) (𝓝 0) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hsquareNormDerivative).2
  have hmodelSlope : Filter.Tendsto (slope model source)
      (𝓝[>] source) (𝓝 1) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hmodelDerivative).2
  have hslopeRatio : Filter.Tendsto
      (slope squareNorm source / slope model source)
      (𝓝[>] source) (𝓝 0) := by
    simpa only [zero_div] using hsquareNormSlope.div hmodelSlope one_ne_zero
  have hmodelDerivativeTendsto : Filter.Tendsto
      (fun time => deriv (sn curvature) (time - source))
      (𝓝[>] source) (𝓝 1) := by
    have hcontinuous :=
      (hasDerivAt_deriv_sn_sub_source hcurvature source source).continuousAt
    have hfull := hcontinuous
    change Filter.Tendsto (fun time => deriv (sn curvature) (time - source))
      (𝓝 source) (𝓝 (deriv (sn curvature) (source - source))) at hfull
    rw [sub_self, deriv_sn_at_zero] at hfull
    exact hfull.mono_left inf_le_left
  have hproduct := hslopeRatio.mul hmodelDerivativeTendsto
  have heq : modelLogBoundary curvature source curve field =ᶠ[𝓝[>] source]
      (fun time =>
        (slope squareNorm source time / slope model source time) *
          deriv (sn curvature) (time - source)) := by
    filter_upwards [self_mem_nhdsWithin] with time htime
    have htimeSource : time - source ≠ 0 := ne_of_gt (sub_pos.2 htime)
    unfold modelLogBoundary modelLogDerivative
    rw [slope_def_field, slope_def_field, hsquareNormSource, hmodelSource]
    simp only [sub_zero, squareNorm, model]
    field_simp
  have hproduct' : Filter.Tendsto
      (fun time =>
        (slope squareNorm source time / slope model source time) *
          deriv (sn curvature) (time - source))
      (𝓝[>] source) (𝓝 0) := by
    simpa only [Pi.div_apply, zero_mul] using hproduct
  exact hproduct'.congr' heq.symm

structure UpperRauchComparisonAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (jacobi : FieldAlong (I := I) curve)
    (curvature source last : ℝ) : Prop where
  normalJacobi : AdmissibleNormalJacobiOn
    (I := I) (M := M) cov htor curve jacobi source last
  velocity_unit : ∀ time ∈ Icc source last,
    ‖curveVelocity (I := I) curve time‖ = 1

theorem upperRauch_indexForm_ge_modelLogBoundary_of_integrability
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M)
    (jacobi : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (source last : ℝ)
    (data : UpperRauchComparisonAt
      (I := I) (M := M) cov htor curve jacobi curvature source last)
    (hremainder : ∀ first ∈ Ioc source last,
      IntervalIntegrable
        (fun time => inner ℝ
          (upperRauchRemainder curvature source curve jacobi time)
          (upperRauchRemainder curvature source curve jacobi time))
        volume first last)
    (hboundary : ∀ first ∈ Ioc source last,
      IntervalIntegrable
        (modelLogBoundaryDerivative curvature source curve jacobi)
        volume first last)
    (hwindow : last - source < Real.pi / Real.sqrt curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      sectionalCurvature (I := I) cov htor frame ≤ curvature) :
    modelLogBoundary curvature source curve jacobi last ≤
      indexForm (I := I) (M := M) cov htor curve source last jacobi jacobi := by
  have hsourceLast := data.normalJacobi.source_lt_last
  have hmodelPos (time : ℝ) (htime : time ∈ Ioc source last) :
      0 < sn curvature (time - source) := by
    apply sn_pos hcurvature
    · exact sub_pos.2 htime.1
    · linarith [htime.2, hwindow]
  have htruncated (first : ℝ) (hfirst : first ∈ Ioc source last) :
      modelLogBoundary curvature source curve jacobi last -
          modelLogBoundary curvature source curve jacobi first ≤
        indexForm (I := I) (M := M) cov htor curve first last jacobi jacobi := by
    have hindexIntegrable : IndexFormIntegrable
        (I := I) (M := M) cov htor curve first last jacobi jacobi :=
      (data.normalJacobi.self_integrable hmet).mono_set (by
        rw [uIcc_of_le hfirst.2, uIcc_of_le hsourceLast.le]
        exact Icc_subset_Icc hfirst.1.le le_rfl)
    have hsumIntegrable :=
      (hremainder first hfirst).add (hboundary first hfirst)
    have hpointwise (time : ℝ) (htime : time ∈ Icc first last) :=
      upperRauch_indexFormIntegrand_ge
        (I := I) (M := M) cov htor curve jacobi curvature source time
          (data.velocity_unit time ⟨hfirst.1.le.trans htime.1, htime.2⟩)
          (data.normalJacobi.normal time
            ⟨hfirst.1.le.trans htime.1, htime.2⟩) hsectional
    have hintegral := intervalIntegral.integral_mono_on hfirst.2
      hsumIntegrable hindexIntegrable hpointwise
    have hboundaryDerivative (time : ℝ) (htime : time ∈ Icc first last) :
        HasDerivAt (modelLogBoundary curvature source curve jacobi)
          (modelLogBoundaryDerivative curvature source curve jacobi time) time := by
      have hpositionTime : DifferentiableAt ℝ
          (curveCoordinate (I := I) (curve time) curve) time :=
        (data.normalJacobi.position_regular time).differentiableAt (by norm_num)
      have hjacobiTime : FieldAlongDifferentiableAt (I := I) curve jacobi time :=
        (data.normalJacobi.jacobi.2 time
          ⟨hfirst.1.le.trans htime.1, htime.2⟩).1.1
      exact modelLogBoundary_hasDerivAt
        (I := I) (M := M) curve jacobi hcurvature source time
          data.normalJacobi.curve_continuous hpositionTime hjacobiTime
          (ne_of_gt (hmodelPos time
            ⟨hfirst.1.trans_le htime.1, htime.2⟩))
    have hboundaryContinuous : ContinuousOn
        (modelLogBoundary curvature source curve jacobi) (Icc first last) :=
      fun time htime =>
        (hboundaryDerivative time htime).continuousAt.continuousWithinAt
    have hfundamental := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      hfirst.2 hboundaryContinuous
        (fun time htime => hboundaryDerivative time ⟨htime.1.le, htime.2.le⟩)
        (hboundary first hfirst)
    have hsquareNonnegative : 0 ≤
        ∫ time in first..last, inner ℝ
          (upperRauchRemainder curvature source curve jacobi time)
          (upperRauchRemainder curvature source curve jacobi time) := by
      apply intervalIntegral.integral_nonneg hfirst.2
      intro time _
      exact real_inner_self_nonneg
    rw [intervalIntegral.integral_add
      (hremainder first hfirst) (hboundary first hfirst), hfundamental] at hintegral
    unfold indexForm
    linarith
  have hindexTendsto := indexForm_tendsto_left_nhdsGT
    (I := I) (M := M) cov htor curve jacobi hsourceLast
      (data.normalJacobi.self_integrable hmet)
  have hpositionSource : DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve source) curve) source :=
    (data.normalJacobi.position_regular source).differentiableAt (by norm_num)
  have hjacobiSource : FieldAlongDifferentiableAt (I := I) curve jacobi source :=
    (data.normalJacobi.jacobi.2 source ⟨le_rfl, hsourceLast.le⟩).1.1
  have hboundaryTendsto := modelLogBoundary_tendsto_zero
    (I := I) (M := M) curve jacobi hcurvature source
      data.normalJacobi.curve_continuous hpositionSource hjacobiSource
        data.normalJacobi.source_zero
  have hsumTendsto := hindexTendsto.add hboundaryTendsto
  have heventually : ∀ᶠ first in 𝓝[>] source,
      modelLogBoundary curvature source curve jacobi last ≤
        indexForm (I := I) (M := M) cov htor curve first last jacobi jacobi +
          modelLogBoundary curvature source curve jacobi first := by
    filter_upwards [Ioc_mem_nhdsGT hsourceLast] with first hfirst
    linarith [htruncated first hfirst]
  simpa only [add_zero] using ge_of_tendsto hsumTendsto heventually

theorem UpperRauchComparisonAt.logarithmicDerivative_of_integrability
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (source last : ℝ)
    (data : UpperRauchComparisonAt
      (I := I) (M := M) cov htor curve jacobi curvature source last)
    (hremainder : ∀ first ∈ Ioc source last,
      IntervalIntegrable
        (fun time => inner ℝ
          (upperRauchRemainder curvature source curve jacobi time)
          (upperRauchRemainder curvature source curve jacobi time))
        volume first last)
    (hboundary : ∀ first ∈ Ioc source last,
      IntervalIntegrable
        (modelLogBoundaryDerivative curvature source curve jacobi)
        volume first last)
    (hwindow : last - source < Real.pi / Real.sqrt curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      sectionalCurvature (I := I) cov htor frame ≤ curvature) :
    deriv (sn curvature) (last - source) /
          sn curvature (last - source) *
        inner ℝ (jacobi last) (jacobi last) ≤
      inner ℝ
        (covariantDerivativeAlong (I := I) (M := M) curve jacobi last)
        (jacobi last) := by
  have hindexBound := upperRauch_indexForm_ge_modelLogBoundary_of_integrability
    (I := I) (M := M) cov htor hmet curve jacobi hcurvature source last data
      hremainder hboundary hwindow hsectional
  have hboundary := indexForm_jacobi_right
    (I := I) (M := M) cov htor hmet curve jacobi jacobi
      data.normalJacobi.source_lt_last.le data.normalJacobi.curve_continuous
      (fun time htime =>
        (data.normalJacobi.position_regular time).differentiableAt (by norm_num))
      (fun time htime => (data.normalJacobi.jacobi.2 time htime).1.1)
      data.normalJacobi.jacobi (data.normalJacobi.self_integrable hmet)
  rw [hboundary, data.normalJacobi.source_zero, inner_zero_left, sub_zero] at hindexBound
  unfold modelLogBoundary modelLogDerivative at hindexBound
  rw [real_inner_comm
    (covariantDerivativeAlong (I := I) (M := M) curve jacobi last)
    (jacobi last)] at hindexBound
  exact hindexBound

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem upperRauch_ratioSquared_monotoneOn
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {source first last : ℝ} (hsourceFirst : source < first)
    (hwindow : last - source < Real.pi / Real.sqrt curvature)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last, DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfield : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve field time)
    (hlogarithmic : ∀ time ∈ Icc first last,
      deriv (sn curvature) (time - source) /
            sn curvature (time - source) *
          inner ℝ (field time) (field time) ≤
        inner ℝ
          (covariantDerivativeAlong (I := I) (M := M) curve field time)
          (field time)) :
    MonotoneOn (rauchRatioSquared curvature source curve field) (Icc first last) := by
  have hmodelPos (time : ℝ) (htime : time ∈ Icc first last) :
      0 < sn curvature (time - source) := by
    apply sn_pos hcurvature
    · linarith [htime.1]
    · linarith [htime.2, hwindow]
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc first last)
  · intro time htime
    exact (rauchRatioSquared_hasDerivAt
      (I := I) (M := M) curve field hcurvature source time hcurve
        (hposition time htime) (hfield time htime)
        (ne_of_gt (hmodelPos time htime))).continuousAt.continuousWithinAt
  · intro time htime
    rw [interior_Icc] at htime
    have htimeClosed : time ∈ Icc first last := ⟨htime.1.le, htime.2.le⟩
    exact (rauchRatioSquared_hasDerivAt
      (I := I) (M := M) curve field hcurvature source time hcurve
        (hposition time htimeClosed) (hfield time htimeClosed)
        (ne_of_gt (hmodelPos time htimeClosed))).hasDerivWithinAt
  · intro time htime
    rw [interior_Icc] at htime
    have htimeClosed : time ∈ Icc first last := ⟨htime.1.le, htime.2.le⟩
    let model := sn curvature (time - source)
    let modelDerivative := deriv (sn curvature) (time - source)
    let fieldNormSq := inner ℝ (field time) (field time)
    let pairing := inner ℝ
      (covariantDerivativeAlong (I := I) (M := M) curve field time) (field time)
    have hmodel : 0 < model := hmodelPos time htimeClosed
    have hscaled : modelDerivative * fieldNormSq ≤ model * pairing := by
      have hlog : modelDerivative * fieldNormSq / model ≤ pairing := by
        calc
          modelDerivative * fieldNormSq / model =
              modelDerivative / model * fieldNormSq := by field_simp
          _ ≤ pairing := by
            simpa only [model, modelDerivative, fieldNormSq, pairing] using
              hlogarithmic time htimeClosed
      simpa only [mul_comm] using (div_le_iff₀ hmodel).mp hlog
    unfold rauchRatioSquaredDerivative
    apply div_nonneg
    · change 0 ≤ 2 * pairing * model ^ 2 - fieldNormSq * (2 * model * modelDerivative)
      nlinarith
    · positivity

theorem upperRauch_norm_ge_of_integrability
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {source first last : ℝ} (hsourceFirst : source < first)
    (hfirstLast : first ≤ last)
    (hwindow : last - source < Real.pi / Real.sqrt curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      sectionalCurvature (I := I) cov htor frame ≤ curvature)
    (data : ∀ time ∈ Icc first last, UpperRauchComparisonAt
      (I := I) (M := M) cov htor curve jacobi curvature source time)
    (hremainder : ∀ time (_htime : time ∈ Icc first last),
      ∀ truncated ∈ Ioc source time, IntervalIntegrable
        (fun current => inner ℝ
          (upperRauchRemainder curvature source curve jacobi current)
          (upperRauchRemainder curvature source curve jacobi current))
        volume truncated time)
    (hboundary : ∀ time (_htime : time ∈ Icc first last),
      ∀ truncated ∈ Ioc source time, IntervalIntegrable
        (modelLogBoundaryDerivative curvature source curve jacobi)
        volume truncated time) :
    sn curvature (last - source) * ‖jacobi first‖ ≤
      sn curvature (first - source) * ‖jacobi last‖ := by
  let lastData := data last ⟨hfirstLast, le_rfl⟩
  have hlogarithmic (time : ℝ) (htime : time ∈ Icc first last) :=
    (data time htime).logarithmicDerivative_of_integrability
      (I := I) (M := M) cov htor hmet curve jacobi hcurvature source time
        (hremainder time htime) (hboundary time htime)
        (by linarith [htime.2, hwindow]) hsectional
  have hmonotone := upperRauch_ratioSquared_monotoneOn
    (I := I) (M := M) curve jacobi hcurvature hsourceFirst hwindow
      lastData.normalJacobi.curve_continuous
      (fun time htime =>
        (lastData.normalJacobi.position_regular time).differentiableAt (by norm_num))
      (fun time htime => (lastData.normalJacobi.jacobi.2 time
        ⟨hsourceFirst.le.trans htime.1, htime.2⟩).1.1)
      hlogarithmic
  have hratio := hmonotone (show first ∈ Icc first last from ⟨le_rfl, hfirstLast⟩)
    (show last ∈ Icc first last from ⟨hfirstLast, le_rfl⟩) hfirstLast
  have hfirstModel : 0 < sn curvature (first - source) := by
    apply sn_pos hcurvature
    · linarith
    · linarith [hfirstLast, hwindow]
  have hlastModel : 0 < sn curvature (last - source) := by
    apply sn_pos hcurvature
    · linarith
    · exact hwindow
  unfold rauchRatioSquared at hratio
  have hcross := (div_le_div_iff₀ (sq_pos_of_pos hfirstModel)
    (sq_pos_of_pos hlastModel)).mp hratio
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcross
  apply (sq_le_sq₀
    (mul_nonneg hlastModel.le (norm_nonneg _))
    (mul_nonneg hfirstModel.le (norm_nonneg _))).mp
  nlinarith

theorem AdmissibleNormalJacobiOn.of_geometric
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (source last : ℝ) (hsourceLast : source < last)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hvelocityParallel : IsParallelAlong (I := I) (M := M) curve
      (curveVelocity (I := I) curve))
    (hjacobi : IsJacobiField
      (I := I) (M := M) cov htor curve field)
    (hsourceZero : field source = 0)
    (hnormal : ∀ time ∈ Icc source last,
      inner ℝ (field time) (curveVelocity (I := I) curve time) = 0) :
    AdmissibleNormalJacobiOn
      (I := I) (M := M) cov htor curve field source last where
  source_lt_last := hsourceLast
  geodesic := hgeodesic
  curve_continuous := hcurve
  position_regular := hposition
  jacobi := ⟨hjacobi.1, fun time _ => hjacobi.2 time (Set.mem_univ time)⟩
  jacobi_global := hjacobi
  source_zero := hsourceZero
  normal := hnormal
  velocity_parallel := hvelocityParallel

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem isParallelAlong_fieldAlongTwiceDifferentiableAt
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (hcurve : Continuous curve)
    (hparallel : IsParallelAlong (I := I) (M := M) curve field)
    (time : ℝ) :
    FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve field time := by
  have hparallelAt := hparallel time (Set.mem_univ time)
  refine ⟨hparallelAt.2.1, ?_⟩
  have hzero := fieldAlongDifferentiableAt_zero
    (I := I) curve time hcurve hparallelAt.1
  apply fieldAlongDifferentiableAt_congr_of_eventuallyEq
    (I := I) curve (fun _ => 0)
      (fun current => covariantDerivativeAlong
        (I := I) (M := M) curve field current) time
      (Filter.Eventually.of_forall fun current => by
        symm
        exact (hparallel current (Set.mem_univ current)).2.2) hzero

theorem parallelUnitNormal_indexForm_neg
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (parallel : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first < last)
    (hcurve : Continuous curve)
    (hposition : ∀ time ∈ Icc first last, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hvelocityRegular : ∀ time ∈ Icc first last,
      FieldAlongDifferentiableAt (I := I) curve
        (curveVelocity (I := I) curve) time)
    (hparallel : IsParallelAlong (I := I) (M := M) curve parallel)
    (hvelocityUnit : ∀ time ∈ Icc first last,
      ‖curveVelocity (I := I) curve time‖ = 1)
    (hnormal : ∀ time ∈ Icc first last,
      inner ℝ (parallel time) (curveVelocity (I := I) curve time) = 0)
    (hparallelUnit : ∀ time ∈ Icc first last,
      inner ℝ (parallel time) (parallel time) = 1)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      1 ≤ sectionalCurvature (I := I) cov htor frame) :
    indexForm (I := I) (M := M) cov htor curve first last parallel parallel < 0 := by
  have hintegrable : IndexFormIntegrable
      (I := I) (M := M) cov htor curve first last parallel parallel := by
    apply indexFormIntegrable_of_twiceDifferentiable
      (I := I) (M := M) cov htor hmet curve parallel parallel
        hfirstLast.le hcurve hposition hvelocityRegular
    · intro time _
      exact isParallelAlong_fieldAlongTwiceDifferentiableAt
        (I := I) (M := M) curve parallel hcurve hparallel time
    · intro time _
      exact isParallelAlong_fieldAlongTwiceDifferentiableAt
        (I := I) (M := M) curve parallel hcurve hparallel time
  have hpointwise (time : ℝ) (htime : time ∈ Icc first last) :
      indexFormIntegrand (I := I) (M := M) cov htor curve
          parallel parallel time ≤ -1 := by
    have hbound := scalarParallel_indexFormIntegrand_le
      (I := I) (M := M) cov htor curve parallel (fun _ => 1) 1 time
        hcurve hparallel (differentiableAt_const (1 : ℝ))
        (hvelocityUnit time htime) (hnormal time htime) hsectional
    simp only [one_smul, deriv_const, one_pow,
      hparallelUnit time htime, mul_one] at hbound
    norm_num at hbound ⊢
    exact hbound
  have hbound := intervalIntegral.integral_mono_on hfirstLast.le
    hintegrable (continuous_const.intervalIntegrable first last) hpointwise
  have hlength : (∫ _ in first..last, (-1 : ℝ)) = -(last - first) := by
    rw [intervalIntegral.integral_const]
    simp
  have hindexBound :
      indexForm (I := I) (M := M) cov htor curve first last parallel parallel ≤
        -(last - first) := by
    rw [indexForm]
    exact hbound.trans_eq hlength
  linarith

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem radialComparisonField_fieldAlongTwiceDifferentiableAt
    (curve : ℝ → M) (parallel : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (source last time : ℝ) (hcurve : Continuous curve)
    (hparallel : IsParallelAlong (I := I) (M := M) curve parallel) :
    FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve
      (radialComparisonField curvature source last curve parallel) time := by
  have hparallelAt := hparallel time (Set.mem_univ time)
  have hscalar := (hasDerivAt_radialComparisonScalar
    hcurvature source last time).differentiableAt
  have hfield := fieldAlongDifferentiableAt_smul
    (I := I) curve parallel (radialComparisonScalar curvature source last) time
      hcurve hparallelAt.1 hparallelAt.2.1 hscalar
  refine ⟨hfield, ?_⟩
  let scalarDerivative : ℝ → ℝ := fun current =>
    deriv (sn curvature) (current - source) / sn curvature (last - source)
  have hscalarDerivative : DifferentiableAt ℝ scalarDerivative time := by
    exact (hasDerivAt_deriv_sn_sub_source hcurvature source time).differentiableAt.div_const _
  have hscaled := fieldAlongDifferentiableAt_smul
    (I := I) curve parallel scalarDerivative time hcurve hparallelAt.1
      hparallelAt.2.1 hscalarDerivative
  apply fieldAlongDifferentiableAt_congr_of_eventuallyEq
    (I := I) curve (fun current => scalarDerivative current • parallel current)
      (fun current => covariantDerivativeAlong (I := I) (M := M) curve
        (radialComparisonField curvature source last curve parallel) current) time
      (Filter.Eventually.of_forall fun current => by
        symm
        exact covariantDerivativeAlong_radialComparisonField
          (I := I) (M := M) curve parallel hcurvature source last current
            hcurve hparallel) hscaled

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem fieldAlongTwiceDifferentiable_const_smul
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (scalar : ℝ)
    (hcurve : Continuous curve)
    (hcurveDifferentiable : ∀ time, CurveDifferentiableAt (I := I) curve time)
    (hfield : ∀ time,
      FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve field time)
    (time : ℝ) :
    FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve
      (fun current => scalar • field current) time := by
  have hfirst := fieldAlongDifferentiableAt_const_smul
    (I := I) curve field scalar time hcurve (hcurveDifferentiable time) (hfield time).1
  refine ⟨hfirst, ?_⟩
  have hscaledDerivative := fieldAlongDifferentiableAt_const_smul
    (I := I) curve
      (fun current => covariantDerivativeAlong (I := I) (M := M) curve field current)
      scalar time hcurve (hcurveDifferentiable time) (hfield time).2
  apply fieldAlongDifferentiableAt_congr_of_eventuallyEq
    (I := I) curve
      (fun current => scalar • covariantDerivativeAlong
        (I := I) (M := M) curve field current)
      (fun current => covariantDerivativeAlong (I := I) (M := M) curve
        (fun value => scalar • field value) current) time
      (Filter.Eventually.of_forall fun current => by
        change scalar • covariantDerivativeAlong
          (I := I) (M := M) curve field current =
            covariantDerivativeAlong (I := I) (M := M) curve
              (fun value => scalar • field value) current
        have hcoordinate := (fieldAlongDifferentiableAt_iff_inChart
          (I := I) (curve current) curve field current hcurve
            (mem_extChartAt_source (curve current)) (hcurveDifferentiable current)).mp
              (hfield current).1
        rw [covariantDerivativeAlong_smul
          (I := I) (M := M) curve field (fun _ => scalar) current
            hcurve.continuousAt hcoordinate (differentiableAt_const scalar)]
        simp only [deriv_const, zero_smul, zero_add]) hscaledDerivative

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem fieldAlongTwiceDifferentiable_add
    (curve : ℝ → M) (first second : FieldAlong (I := I) curve)
    (hcurve : Continuous curve)
    (hcurveDifferentiable : ∀ time, CurveDifferentiableAt (I := I) curve time)
    (hfirst : ∀ time,
      FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve first time)
    (hsecond : ∀ time,
      FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve second time)
    (time : ℝ) :
    FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve
      (fun current => first current + second current) time := by
  have hsum := fieldAlongDifferentiableAt_add
    (I := I) curve first second time hcurve (hcurveDifferentiable time)
      (hfirst time).1 (hsecond time).1
  refine ⟨hsum, ?_⟩
  have hsumDerivative := fieldAlongDifferentiableAt_add
    (I := I) curve
      (fun current => covariantDerivativeAlong (I := I) (M := M) curve first current)
      (fun current => covariantDerivativeAlong (I := I) (M := M) curve second current)
      time hcurve (hcurveDifferentiable time) (hfirst time).2 (hsecond time).2
  apply fieldAlongDifferentiableAt_congr_of_eventuallyEq
    (I := I) curve
      (fun current => covariantDerivativeAlong (I := I) (M := M) curve first current +
        covariantDerivativeAlong (I := I) (M := M) curve second current)
      (fun current => covariantDerivativeAlong (I := I) (M := M) curve
        (fun value => first value + second value) current) time
      (Filter.Eventually.of_forall fun current => by
        have hfirstCoordinate := (fieldAlongDifferentiableAt_iff_inChart
          (I := I) (curve current) curve first current hcurve
            (mem_extChartAt_source (curve current)) (hcurveDifferentiable current)).mp
              (hfirst current).1
        have hsecondCoordinate := (fieldAlongDifferentiableAt_iff_inChart
          (I := I) (curve current) curve second current hcurve
            (mem_extChartAt_source (curve current)) (hcurveDifferentiable current)).mp
              (hsecond current).1
        symm
        exact covariantDerivativeAlong_add
          (I := I) (M := M) curve first second current hcurve.continuousAt
            hfirstCoordinate hsecondCoordinate) hsumDerivative

set_option maxHeartbeats 2000000 in
noncomputable def LowerRauchComparisonAt.canonical
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (source last : ℝ) (hsourceLast : source < last)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hvelocityParallel : IsParallelAlong (I := I) (M := M) curve
      (curveVelocity (I := I) curve))
    (hvelocityUnit : ∀ time ∈ Icc source last,
      ‖curveVelocity (I := I) curve time‖ = 1)
    (hjacobi : IsJacobiField (I := I) (M := M) cov htor curve jacobi)
    (hsourceZero : jacobi source = 0)
    (hnormal : ∀ time ∈ Icc source last,
      inner ℝ (jacobi time) (curveVelocity (I := I) curve time) = 0)
    (hfinrank : 0 < Module.finrank ℝ E)
    (times : Set ℝ) (htimesOpen : IsOpen times)
    (hnoConjugate : HasNoConjugateTimesOn
      (I := I) (M := M) cov htor curve source times)
    (hintervalTimes : Ioc source last ⊆ times)
    (hwindow : last - source < Real.pi / Real.sqrt curvature) :
    LowerRauchComparisonAt
      (I := I) (M := M) cov htor hmet curve jacobi curvature source last := by
  let normalJacobi : AdmissibleNormalJacobiOn
      (I := I) (M := M) cov htor curve jacobi source last :=
    AdmissibleNormalJacobiOn.of_geometric
      (I := I) (M := M) cov htor curve jacobi source last hsourceLast
        hgeodesic hcurve hposition hvelocityParallel
        hjacobi hsourceZero hnormal
  let parallel := endpointParallelField
    (I := I) (M := M) curve last hcurve hfinrank hposition jacobi
  let variation := canonicalLowerRauchVariation
    (I := I) (M := M) curvature source last curve hcurve hfinrank hposition jacobi
  let difference := canonicalLowerRauchDifference
    (I := I) (M := M) curvature source last curve hcurve hfinrank hposition jacobi
  have hparallel : IsParallelAlong (I := I) (M := M) curve parallel :=
    parallelTransportField_isParallelAlong
      (I := I) (M := M) curve last hcurve hfinrank hposition (jacobi last)
  have hcurveDifferentiable (time : ℝ) : CurveDifferentiableAt (I := I) curve time :=
    ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time),
      (hposition time).differentiableAt (by norm_num)⟩
  have hjacobiTwice (time : ℝ) : FieldAlongTwiceDifferentiableAt
      (I := I) (M := M) curve jacobi time :=
    (hjacobi.2 time (Set.mem_univ time)).1
  have hvariationTwice (time : ℝ) : FieldAlongTwiceDifferentiableAt
      (I := I) (M := M) curve variation time :=
    radialComparisonField_fieldAlongTwiceDifferentiableAt
      (I := I) (M := M) curve parallel hcurvature source last time hcurve hparallel
  have hnegativeTwice (time : ℝ) : FieldAlongTwiceDifferentiableAt
      (I := I) (M := M) curve (fun current => (-1 : ℝ) • jacobi current) time :=
    fieldAlongTwiceDifferentiable_const_smul
      (I := I) (M := M) curve jacobi (-1 : ℝ) hcurve hcurveDifferentiable
        hjacobiTwice time
  have hdifferenceTwice (time : ℝ) : FieldAlongTwiceDifferentiableAt
      (I := I) (M := M) curve difference time := by
    change FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve
      (fun current => variation current + (-1 : ℝ) • jacobi current) time
    exact fieldAlongTwiceDifferentiable_add
      (I := I) (M := M) curve variation
        (fun current => (-1 : ℝ) • jacobi current) hcurve hcurveDifferentiable
        hvariationTwice hnegativeTwice time
  have hvelocity (time : ℝ) : FieldAlongDifferentiableAt (I := I) curve
      (curveVelocity (I := I) curve) time :=
    (hvelocityParallel time (Set.mem_univ time)).2.1
  have hjacobiVariation : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last jacobi variation :=
    indexFormIntegrable_of_twiceDifferentiable
      (I := I) (M := M) cov htor hmet curve jacobi variation hsourceLast.le hcurve
        (fun time _ => hposition time) (fun time _ => hvelocity time)
        (fun time _ => hjacobiTwice time) (fun time _ => hvariationTwice time)
  have hvariationJacobi : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last variation jacobi :=
    indexFormIntegrable_of_twiceDifferentiable
      (I := I) (M := M) cov htor hmet curve variation jacobi hsourceLast.le hcurve
        (fun time _ => hposition time) (fun time _ => hvelocity time)
        (fun time _ => hvariationTwice time) (fun time _ => hjacobiTwice time)
  have hvariationVariation : IndexFormIntegrable
      (I := I) (M := M) cov htor curve source last variation variation :=
    indexFormIntegrable_of_twiceDifferentiable
      (I := I) (M := M) cov htor hmet curve variation variation hsourceLast.le hcurve
        (fun time _ => hposition time) (fun time _ => hvelocity time)
        (fun time _ => hvariationTwice time) (fun time _ => hvariationTwice time)
  have hcoordinateSquare :
      let hinjective :=
        (hasNoConjugateTimesOn_iff_isZeroInitialJacobiEndpointInjectiveOn
          (I := I) (M := M) cov htor hmet curve source times hgeodesic hcurve
            hposition).mp hnoConjugate
      ∀ first ∈ Ioc source last, IntervalIntegrable
        (fun time => inner ℝ
          (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
            (zeroInitialJacobiBasisField
              (I := I) (M := M) cov htor hmet curve source hcurve hposition)
            (zeroInitialJacobiCoordinatesOn
              (I := I) (M := M) cov htor hmet curve source times hcurve hposition
                hinjective difference) time)
          (jacobiCombinationCoefficientDerivative (I := I) Finset.univ curve
            (zeroInitialJacobiBasisField
              (I := I) (M := M) cov htor hmet curve source hcurve hposition)
            (zeroInitialJacobiCoordinatesOn
              (I := I) (M := M) cov htor hmet curve source times hcurve hposition
                hinjective difference) time)) volume first last := by
    dsimp only
    let hinjective :=
      (hasNoConjugateTimesOn_iff_isZeroInitialJacobiEndpointInjectiveOn
        (I := I) (M := M) cov htor hmet curve source times hgeodesic hcurve
          hposition).mp hnoConjugate
    intro first hfirst
    exact zeroInitialJacobiCoefficientDerivative_square_intervalIntegrable
      (I := I) (M := M) cov htor hmet curve source hgeodesic hcurve hposition
        times htimesOpen hinjective difference hdifferenceTwice hfirst.2
        (fun time htime => hintervalTimes
          ⟨hfirst.1.trans_le htime.1, htime.2⟩)
        (fun _ htime => hfirst.1.trans_le htime.1)
  exact LowerRauchComparisonAt.canonical_of_integrability
    (I := I) (M := M) cov htor hmet curve jacobi hcurvature source last
      normalJacobi hfinrank hvelocityParallel hvelocityUnit times htimesOpen
      hnoConjugate hintervalTimes hwindow hvariationTwice hdifferenceTwice
      hjacobiVariation hvariationJacobi hvariationVariation hcoordinateSquare

theorem curveVelocity_isJacobiField_of_isParallelAlong
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hparallel : IsParallelAlong (I := I) (M := M) curve
      (curveVelocity (I := I) curve)) :
    IsJacobiField (I := I) (M := M) cov htor curve
      (curveVelocity (I := I) curve) := by
  refine ⟨hgeodesic, fun time _ => ?_⟩
  have hparallelAt := hparallel time (Set.mem_univ time)
  have hderivativeZero : (fun current =>
      covariantDerivativeAlong (I := I) (M := M) curve
        (curveVelocity (I := I) curve) current) = fun _ => 0 := by
    funext current
    exact (hparallel current (Set.mem_univ current)).2.2
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
    ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time),
      (hposition time).differentiableAt (by norm_num)⟩
  have hsecondDifferentiable : FieldAlongDifferentiableAt (I := I) curve
      (fun current => covariantDerivativeAlong (I := I) (M := M) curve
        (curveVelocity (I := I) curve) current) time := by
    rw [hderivativeZero]
    exact fieldAlongDifferentiableAt_zero
      (I := I) curve time hcurve hcurveDifferentiable
  have hsecondZero : covariantDerivativeAlong (I := I) (M := M) curve
      (fun current => covariantDerivativeAlong (I := I) (M := M) curve
        (curveVelocity (I := I) curve) current) time = 0 := by
    rw [hderivativeZero]
    exact covariantDerivativeAlong_zero
      (I := I) (M := M) curve time hcurve.continuousAt
  have hcurvatureZero : curvatureAt (I := I) cov htor (curve time)
      (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time)
      (curveVelocity (I := I) curve time) = 0 := by
    let curvatureVector := curvatureAt (I := I) cov htor (curve time)
      (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time)
      (curveVelocity (I := I) curve time)
    have hswap := curvatureAt_swap
      (I := I) cov htor (curve time) (curveVelocity (I := I) curve time)
        (curveVelocity (I := I) curve time) (curveVelocity (I := I) curve time)
    change curvatureVector = -curvatureVector at hswap
    have htwice : (2 : ℝ) • curvatureVector = 0 := by
      rw [two_smul]
      calc
        curvatureVector + curvatureVector = -curvatureVector + curvatureVector := by
          exact congrArg (fun vector => vector + curvatureVector) hswap
        _ = 0 := neg_add_cancel curvatureVector
    exact (smul_eq_zero.mp htwice).resolve_left (by norm_num)
  refine ⟨⟨hparallelAt.2.1, hsecondDifferentiable⟩, ?_⟩
  rw [hsecondZero, hcurvatureZero, add_zero]

theorem jacobi_fixedEndpoints_normal_of_velocity_parallel
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    {source target : ℝ} (hsourceTarget : source < target)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfield : IsJacobiField (I := I) (M := M) cov htor curve field)
    (hfieldSource : field source = 0) (hfieldTarget : field target = 0)
    (hvelocityParallel : IsParallelAlong (I := I) (M := M) curve
      (curveVelocity (I := I) curve)) :
    ∀ time ∈ Icc source target,
      inner ℝ (field time) (curveVelocity (I := I) curve time) = 0 := by
  let velocity := curveVelocity (I := I) curve
  let pairing : ℝ → ℝ := fun time => inner ℝ (field time) (velocity time)
  let pairingDerivative : ℝ := inner ℝ
    (covariantDerivativeAlong (I := I) (M := M) curve field source)
    (velocity source)
  have hvelocityJacobi := curveVelocity_isJacobiField_of_isParallelAlong
    (I := I) (M := M) cov htor curve hfield.1 hcurve hposition hvelocityParallel
  have hfieldOn : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve field (Icc source target) :=
    ⟨hfield.1, fun time htime => hfield.2 time (Set.mem_univ time)⟩
  have hvelocityOn : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve velocity (Icc source target) :=
    ⟨hvelocityJacobi.1,
      fun time htime => hvelocityJacobi.2 time (Set.mem_univ time)⟩
  have hpairingDerivativeConstant (time : ℝ) (htime : time ∈ Icc source target) :
      inner ℝ
          (covariantDerivativeAlong (I := I) (M := M) curve field time)
          (velocity time) = pairingDerivative := by
    have hwronskian := jacobiWronskian_last_eq_first
      (I := I) (M := M) cov htor hmet curve field velocity htime.1 hcurve
        (fun current hcurrent =>
          (hposition current).differentiableAt (by norm_num))
        ⟨hfieldOn.1, fun current hcurrent => hfieldOn.2 current
          ⟨hcurrent.1, hcurrent.2.trans htime.2⟩⟩
        ⟨hvelocityOn.1, fun current hcurrent => hvelocityOn.2 current
          ⟨hcurrent.1, hcurrent.2.trans htime.2⟩⟩
    have hvelocityTime : covariantDerivativeAlong (I := I) (M := M) curve
        velocity time = 0 :=
      (hvelocityParallel time (Set.mem_univ time)).2.2
    have hvelocitySource : covariantDerivativeAlong (I := I) (M := M) curve
        velocity source = 0 :=
      (hvelocityParallel source (Set.mem_univ source)).2.2
    unfold jacobiWronskian at hwronskian
    rw [hvelocityTime, hvelocitySource, hfieldSource] at hwronskian
    simp only [inner_zero_right, zero_sub] at hwronskian
    change -inner ℝ
        (covariantDerivativeAlong (I := I) (M := M) curve field time)
        (velocity time) = -pairingDerivative at hwronskian
    exact neg_injective hwronskian
  have hpairingHasDeriv (time : ℝ) (htime : time ∈ Icc source target) :
      HasDerivAt pairing pairingDerivative time := by
    have hfieldAt := (hfieldOn.2 time htime).1.1
    have hvelocityAt := (hvelocityParallel time (Set.mem_univ time)).2.1
    have hpositionTime : DifferentiableAt ℝ
        (curveCoordinate (I := I) (curve time) curve) time :=
      (hposition time).differentiableAt (by norm_num)
    have hderivative := fieldAlong_inner_hasDerivAt
      (I := I) (M := M) curve field velocity time hcurve
        hpositionTime hfieldAt hvelocityAt
    have hvelocityZero := (hvelocityParallel time (Set.mem_univ time)).2.2
    apply hderivative.congr_deriv
    rw [hvelocityZero, inner_zero_right, add_zero,
      hpairingDerivativeConstant time htime]
  have hpairingContinuous : ContinuousOn pairing (Icc source target) :=
    fun time htime => (hpairingHasDeriv time htime).continuousAt.continuousWithinAt
  have htargetFormula := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hsourceTarget.le hpairingContinuous
      (fun time htime => hpairingHasDeriv time ⟨htime.1.le, htime.2.le⟩)
      (intervalIntegrable_const : IntervalIntegrable
        (fun _ : ℝ => pairingDerivative) volume source target)
  have hpairingDerivativeZero : pairingDerivative = 0 := by
    simp only [pairing, hfieldSource, hfieldTarget, inner_zero_left,
      sub_self, intervalIntegral.integral_const, smul_eq_mul] at htargetFormula
    nlinarith
  intro time htime
  have hsub : Icc source time ⊆ Icc source target := by
    intro current hcurrent
    exact ⟨hcurrent.1, hcurrent.2.trans htime.2⟩
  have htimeFormula := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    htime.1
      (hpairingContinuous.mono hsub)
      (fun current hcurrent =>
        hpairingHasDeriv current ⟨hcurrent.1.le, hcurrent.2.le.trans htime.2⟩)
      (intervalIntegrable_const : IntervalIntegrable
        (fun _ : ℝ => pairingDerivative) volume source time)
  simp only [pairing, hfieldSource, inner_zero_left, hpairingDerivativeZero,
    intervalIntegral.integral_zero, sub_zero] at htimeFormula
  exact htimeFormula.symm

set_option maxHeartbeats 2000000 in
theorem inner_geodesicVelocityVariation_curveVelocity
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (tangent direction : TangentSpace I p)
    (target : ℝ) (htarget : 0 ≤ target) :
    inner ℝ
        (geodesicVelocityVariation
          (I := I) (M := M) p tangent direction target)
        (curveVelocity (I := I)
          (geodesic (I := I) (M := M) p tangent) target) =
      target * inner ℝ direction tangent := by
  let curve := geodesic (I := I) (M := M) p tangent
  let field := geodesicVelocityVariation
    (I := I) (M := M) p tangent direction
  let velocity := curveVelocity (I := I) curve
  let pairing : ℝ → ℝ := fun time => inner ℝ (field time) (velocity time)
  let pairingDerivative : ℝ := inner ℝ
    (covariantDerivativeAlong (I := I) (M := M) curve field 0)
    (velocity 0)
  have hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) p tangent
  have hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time :=
    geodesic_curveCoordinate_contDiffAt_two (I := I) (M := M) p tangent
  have hfield := geodesicVelocityVariation_isJacobiField
    (I := I) (M := M) cov htor hmet p tangent direction
  have hparallel := geodesic_curveVelocity_isParallelAlong
    (I := I) (M := M) p tangent
  have hvelocityJacobi := curveVelocity_isJacobiField_of_isParallelAlong
    (I := I) (M := M) cov htor curve hfield.1 hcurve hposition hparallel
  have hfieldOn : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve field (Icc (0 : ℝ) target) :=
    ⟨hfield.1, fun time _ => hfield.2 time (Set.mem_univ time)⟩
  have hvelocityOn : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve velocity (Icc (0 : ℝ) target) :=
    ⟨hvelocityJacobi.1,
      fun time _ => hvelocityJacobi.2 time (Set.mem_univ time)⟩
  have hfieldZero : field 0 = 0 := by
    exact geodesicVelocityVariation_zero
      (I := I) (M := M) p tangent direction
  have hpairingDerivativeConstant (time : ℝ)
      (htime : time ∈ Icc (0 : ℝ) target) :
      inner ℝ
          (covariantDerivativeAlong (I := I) (M := M) curve field time)
          (velocity time) = pairingDerivative := by
    have hwronskian := jacobiWronskian_last_eq_first
      (I := I) (M := M) cov htor hmet curve field velocity htime.1 hcurve
        (fun current _ => (hposition current).differentiableAt (by norm_num))
        ⟨hfieldOn.1, fun current hcurrent => hfieldOn.2 current
          ⟨hcurrent.1, hcurrent.2.trans htime.2⟩⟩
        ⟨hvelocityOn.1, fun current hcurrent => hvelocityOn.2 current
          ⟨hcurrent.1, hcurrent.2.trans htime.2⟩⟩
    have hvelocityTime : covariantDerivativeAlong (I := I) (M := M) curve
        velocity time = 0 :=
      (hparallel time (Set.mem_univ time)).2.2
    have hvelocityZero : covariantDerivativeAlong (I := I) (M := M) curve
        velocity 0 = 0 :=
      (hparallel 0 (Set.mem_univ 0)).2.2
    unfold jacobiWronskian at hwronskian
    rw [hvelocityTime, hvelocityZero, hfieldZero] at hwronskian
    simp only [inner_zero_right, zero_sub] at hwronskian
    change -inner ℝ
        (covariantDerivativeAlong (I := I) (M := M) curve field time)
        (velocity time) = -pairingDerivative at hwronskian
    exact neg_injective hwronskian
  have hpairingHasDeriv (time : ℝ) (htime : time ∈ Icc (0 : ℝ) target) :
      HasDerivAt pairing pairingDerivative time := by
    have hfieldAt := (hfieldOn.2 time htime).1.1
    have hvelocityAt := (hparallel time (Set.mem_univ time)).2.1
    have hderivative := fieldAlong_inner_hasDerivAt
      (I := I) (M := M) curve field velocity time hcurve
        ((hposition time).differentiableAt (by norm_num)) hfieldAt hvelocityAt
    have hvelocityZero := (hparallel time (Set.mem_univ time)).2.2
    apply hderivative.congr_deriv
    rw [hvelocityZero, inner_zero_right, add_zero,
      hpairingDerivativeConstant time htime]
  have hpairingContinuous : ContinuousOn pairing (Icc (0 : ℝ) target) :=
    fun time htime => (hpairingHasDeriv time htime).continuousAt.continuousWithinAt
  have hformula := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    htarget hpairingContinuous
      (fun time htime => hpairingHasDeriv time ⟨htime.1.le, htime.2.le⟩)
      (intervalIntegrable_const : IntervalIntegrable
        (fun _ : ℝ => pairingDerivative) volume 0 target)
  have hpairingTarget : pairing target = target * pairingDerivative := by
    simp only [pairing, hfieldZero, inner_zero_left,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hformula
    exact hformula.symm
  have hfieldDerivativeZero :
      covariantDerivativeAlong (I := I) (M := M) curve field 0 = direction :=
    geodesicVelocityVariation_covariantDerivative_zero
      (I := I) (M := M) cov htor hmet p tangent direction
  have hvelocityZero : velocity 0 = tangent := by
    have hstate := globalGeodesicOrbit_snd_eq_curveVelocity
      (I := I) (M := M) (⟨p, tangent⟩ : TangentBundle I M) 0
    rw [globalGeodesicOrbit_initial] at hstate
    exact hstate.symm
  have hcurveZero : curve 0 = p := by
    dsimp only [curve, geodesic]
    exact congrArg TotalSpace.proj
      (globalGeodesicOrbit_initial
        (I := I) (M := M) (⟨p, tangent⟩ : TangentBundle I M))
  have hpairingDerivativeValue : pairingDerivative = inner ℝ direction tangent := by
    dsimp only [pairingDerivative]
    rw [hcurveZero] at hfieldDerivativeZero hvelocityZero ⊢
    rw [hfieldDerivativeZero, hvelocityZero]
  change pairing target = target * inner ℝ direction tangent
  rw [hpairingTarget, hpairingDerivativeValue]

set_option maxHeartbeats 2000000 in
theorem inner_expMapTangentMap_curveVelocity
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (tangent direction : TangentSpace I p) :
    inner ℝ
        (expMapTangentMap (I := I) (M := M) p tangent direction)
        (curveVelocity (I := I)
          (geodesic (I := I) (M := M) p tangent) 1) =
      inner ℝ direction tangent := by
  let curve := geodesic (I := I) (M := M) p tangent
  let field := geodesicVelocityVariation
    (I := I) (M := M) p tangent direction
  let velocity := curveVelocity (I := I) curve
  let pairing : ℝ → ℝ := fun time => inner ℝ (field time) (velocity time)
  let pairingDerivative : ℝ := inner ℝ
    (covariantDerivativeAlong (I := I) (M := M) curve field 0)
    (velocity 0)
  have hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) p tangent
  have hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time :=
    geodesic_curveCoordinate_contDiffAt_two (I := I) (M := M) p tangent
  have hfield := geodesicVelocityVariation_isJacobiField
    (I := I) (M := M) cov htor hmet p tangent direction
  have hparallel := geodesic_curveVelocity_isParallelAlong
    (I := I) (M := M) p tangent
  have hvelocityJacobi := curveVelocity_isJacobiField_of_isParallelAlong
    (I := I) (M := M) cov htor curve hfield.1 hcurve hposition hparallel
  have hfieldOn : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve field (Icc (0 : ℝ) 1) :=
    ⟨hfield.1, fun time _ => hfield.2 time (Set.mem_univ time)⟩
  have hvelocityOn : IsJacobiFieldOn
      (I := I) (M := M) cov htor curve velocity (Icc (0 : ℝ) 1) :=
    ⟨hvelocityJacobi.1,
      fun time _ => hvelocityJacobi.2 time (Set.mem_univ time)⟩
  have hfieldZero : field 0 = 0 := by
    exact geodesicVelocityVariation_zero
      (I := I) (M := M) p tangent direction
  have hpairingDerivativeConstant (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) :
      inner ℝ
          (covariantDerivativeAlong (I := I) (M := M) curve field time)
          (velocity time) = pairingDerivative := by
    have hwronskian := jacobiWronskian_last_eq_first
      (I := I) (M := M) cov htor hmet curve field velocity htime.1 hcurve
        (fun current _ => (hposition current).differentiableAt (by norm_num))
        ⟨hfieldOn.1, fun current hcurrent => hfieldOn.2 current
          ⟨hcurrent.1, hcurrent.2.trans htime.2⟩⟩
        ⟨hvelocityOn.1, fun current hcurrent => hvelocityOn.2 current
          ⟨hcurrent.1, hcurrent.2.trans htime.2⟩⟩
    have hvelocityTime : covariantDerivativeAlong (I := I) (M := M) curve
        velocity time = 0 :=
      (hparallel time (Set.mem_univ time)).2.2
    have hvelocityZero : covariantDerivativeAlong (I := I) (M := M) curve
        velocity 0 = 0 :=
      (hparallel 0 (Set.mem_univ 0)).2.2
    unfold jacobiWronskian at hwronskian
    rw [hvelocityTime, hvelocityZero, hfieldZero] at hwronskian
    simp only [inner_zero_right, zero_sub] at hwronskian
    change -inner ℝ
        (covariantDerivativeAlong (I := I) (M := M) curve field time)
        (velocity time) = -pairingDerivative at hwronskian
    exact neg_injective hwronskian
  have hpairingHasDeriv (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) :
      HasDerivAt pairing pairingDerivative time := by
    have hfieldAt := (hfieldOn.2 time htime).1.1
    have hvelocityAt := (hparallel time (Set.mem_univ time)).2.1
    have hderivative := fieldAlong_inner_hasDerivAt
      (I := I) (M := M) curve field velocity time hcurve
        ((hposition time).differentiableAt (by norm_num)) hfieldAt hvelocityAt
    have hvelocityZero := (hparallel time (Set.mem_univ time)).2.2
    apply hderivative.congr_deriv
    rw [hvelocityZero, inner_zero_right, add_zero,
      hpairingDerivativeConstant time htime]
  have hpairingContinuous : ContinuousOn pairing (Icc (0 : ℝ) 1) :=
    fun time htime => (hpairingHasDeriv time htime).continuousAt.continuousWithinAt
  have hformula := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (zero_le_one : (0 : ℝ) ≤ 1) hpairingContinuous
      (fun time htime => hpairingHasDeriv time ⟨htime.1.le, htime.2.le⟩)
      (intervalIntegrable_const : IntervalIntegrable
        (fun _ : ℝ => pairingDerivative) volume 0 1)
  have hpairingOne : pairing 1 = pairingDerivative := by
    simp only [pairing, hfieldZero, inner_zero_left,
      intervalIntegral.integral_const, sub_zero, one_smul] at hformula
    exact hformula.symm
  have hfieldOne : field 1 =
      expMapTangentMap (I := I) (M := M) p tangent direction := by
    exact geodesicVelocityVariation_one
      (I := I) (M := M) p tangent direction
  have hfieldDerivativeZero :
      covariantDerivativeAlong (I := I) (M := M) curve field 0 = direction :=
    geodesicVelocityVariation_covariantDerivative_zero
      (I := I) (M := M) cov htor hmet p tangent direction
  have hvelocityZero : velocity 0 = tangent := by
    have hstate := globalGeodesicOrbit_snd_eq_curveVelocity
      (I := I) (M := M) (⟨p, tangent⟩ : TangentBundle I M) 0
    rw [globalGeodesicOrbit_initial] at hstate
    exact hstate.symm
  have hcurveZero : curve 0 = p := by
    dsimp only [curve, geodesic]
    exact congrArg TotalSpace.proj
      (globalGeodesicOrbit_initial
        (I := I) (M := M) (⟨p, tangent⟩ : TangentBundle I M))
  have hpairingDerivativeValue : pairingDerivative = inner ℝ direction tangent := by
    dsimp only [pairingDerivative]
    rw [hcurveZero] at hfieldDerivativeZero hvelocityZero ⊢
    rw [hfieldDerivativeZero, hvelocityZero]
  change pairing 1 = inner ℝ direction tangent
  rw [hpairingOne]
  exact hpairingDerivativeValue

theorem geodesicVelocityVariation_normal_of_inner_eq_zero
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (tangent direction : TangentSpace I p)
    (horthogonal : inner ℝ direction tangent = 0) (last : ℝ) :
    ∀ time ∈ Icc (0 : ℝ) last,
      inner ℝ
          (geodesicVelocityVariation
            (I := I) (M := M) p tangent direction time)
          (curveVelocity (I := I)
            (geodesic (I := I) (M := M) p tangent) time) = 0 := by
  intro time htime
  rw [inner_geodesicVelocityVariation_curveVelocity
    (I := I) (M := M) cov htor hmet p tangent direction time htime.1,
    horthogonal, mul_zero]

omit [CompleteSpace E] in
theorem globalGeodesicOrbit_snd_norm_eq_initial
    (initial : TangentBundle I M) (time : ℝ) :
    ‖(globalGeodesicOrbit (I := I) (M := M) initial time).2‖ = ‖initial.2‖ := by
  let orbit := globalGeodesicOrbit (I := I) (M := M) initial
  let lower := min 0 time - 1
  let upper := max 0 time + 1
  have hzero : (0 : ℝ) ∈ Ioo lower upper := by
    dsimp only [lower, upper]
    constructor
    · linarith [min_le_left (0 : ℝ) time]
    · linarith [le_max_left (0 : ℝ) time]
  have htime : time ∈ Ioo lower upper := by
    dsimp only [lower, upper]
    constructor
    · linarith [min_le_right (0 : ℝ) time]
    · linarith [le_max_right (0 : ℝ) time]
  have hnorm := tangentNorm_conservation (I := I) (M := M) orbit
    ((globalGeodesicOrbit_isMIntegralCurve
      (I := I) (M := M) initial).isMIntegralCurveOn (Ioo lower upper))
        0 hzero time htime
  have hzeroNorm : ‖(orbit 0).2‖ = ‖initial.2‖ := by
    exact congrArg (fun state : TangentBundle I M => ‖state.2‖)
      (globalGeodesicOrbit_initial (I := I) (M := M) initial)
  exact hnorm.symm.trans hzeroNorm

omit [CompleteSpace E] in
theorem geodesic_curveVelocity_norm_eq_initial
    (p : M) (velocity : TangentSpace I p) (time : ℝ) :
    ‖curveVelocity (I := I)
      (geodesic (I := I) (M := M) p velocity) time‖ = ‖velocity‖ := by
  let initial : TangentBundle I M := ⟨p, velocity⟩
  have hvelocity := globalGeodesicOrbit_snd_eq_curveVelocity
    (I := I) (M := M) initial time
  calc
    ‖curveVelocity (I := I)
        (geodesic (I := I) (M := M) p velocity) time‖ =
        ‖(globalGeodesicOrbit (I := I) (M := M) initial time).2‖ := by
      exact congrArg norm hvelocity.symm
    _ = ‖velocity‖ := globalGeodesicOrbit_snd_norm_eq_initial
      (I := I) (M := M) initial time

theorem zeroField_isJacobiField
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time) :
    IsJacobiField (I := I) (M := M) cov htor curve (fun _ => 0) := by
  refine ⟨hgeodesic, fun time _ => ?_⟩
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
    ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time),
      (hposition time).differentiableAt (by norm_num)⟩
  have hzeroDifferentiable := fieldAlongDifferentiableAt_zero
    (I := I) curve time hcurve hcurveDifferentiable
  have hderivativeZero : (fun current =>
      covariantDerivativeAlong (I := I) (M := M) curve (fun _ => 0) current) =
      fun _ => 0 := by
    funext current
    exact covariantDerivativeAlong_zero
      (I := I) (M := M) curve current hcurve.continuousAt
  have hsecondDifferentiable : FieldAlongDifferentiableAt (I := I) curve
      (fun current => covariantDerivativeAlong (I := I) (M := M) curve
        (fun _ => 0) current) time := by
    rw [hderivativeZero]
    exact hzeroDifferentiable
  have hsecondZero : covariantDerivativeAlong (I := I) (M := M) curve
      (fun current => covariantDerivativeAlong (I := I) (M := M) curve
        (fun _ => 0) current) time = 0 := by
    rw [hderivativeZero]
    exact covariantDerivativeAlong_zero
      (I := I) (M := M) curve time hcurve.continuousAt
  refine ⟨⟨hzeroDifferentiable, hsecondDifferentiable⟩, ?_⟩
  rw [hsecondZero]
  simp only [map_zero, LinearMap.zero_apply, add_zero]

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem upperRauchRemainder_fieldAlongDifferentiableAt
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature) (source time : ℝ)
    (hcurve : Continuous curve)
    (hposition : DifferentiableAt ℝ
      (curveCoordinate (I := I) (curve time) curve) time)
    (hfield : FieldAlongTwiceDifferentiableAt (I := I) (M := M) curve field time)
    (hmodel : sn curvature (time - source) ≠ 0) :
    FieldAlongDifferentiableAt (I := I) curve
      (upperRauchRemainder curvature source curve field) time := by
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve time :=
    ⟨hcurve.continuousAt, curve time, mem_extChartAt_source (curve time), hposition⟩
  have hlog : DifferentiableAt ℝ (fun current =>
      -modelLogDerivative curvature source current) time :=
    (modelLogDerivative_hasDerivAt hcurvature source time hmodel).differentiableAt.neg
  have hscaled := fieldAlongDifferentiableAt_smul
    (I := I) curve field (fun current => -modelLogDerivative curvature source current)
      time hcurve hcurveDifferentiable hfield.1 hlog
  have hscaled' : FieldAlongDifferentiableAt (I := I) curve
      (fun current => -(modelLogDerivative curvature source current • field current)) time := by
    simpa only [neg_smul] using hscaled
  have hsum := fieldAlongDifferentiableAt_add
    (I := I) curve
      (fun current => covariantDerivativeAlong (I := I) (M := M) curve field current)
      (fun current => -(modelLogDerivative curvature source current • field current))
      time hcurve hcurveDifferentiable hfield.2 hscaled'
  apply fieldAlongDifferentiableAt_congr_of_eventuallyEq
    (I := I) curve
      (fun current => covariantDerivativeAlong (I := I) (M := M) curve field current +
        -(modelLogDerivative curvature source current • field current))
      (upperRauchRemainder curvature source curve field) time
      (Filter.Eventually.of_forall fun current => by
        simp only [upperRauchRemainder, sub_eq_add_neg]
        rfl) hsum

structure UpperRauchIntegrabilityAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (curve : ℝ → M)
    (field : FieldAlong (I := I) curve)
    (curvature source last : ℝ) : Prop where
  self_integrable : IndexFormIntegrable
    (I := I) (M := M) cov htor curve source last field field
  remainder_square_integrable : ∀ first ∈ Ioc source last,
    IntervalIntegrable
      (fun time => inner ℝ
        (upperRauchRemainder curvature source curve field time)
        (upperRauchRemainder curvature source curve field time))
      volume first last
  boundary_derivative_integrable : ∀ first ∈ Ioc source last,
    IntervalIntegrable
      (modelLogBoundaryDerivative curvature source curve field)
      volume first last

set_option maxHeartbeats 1000000 in
theorem UpperRauchIntegrabilityAt.of_geometric
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M)
    (field : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (source last : ℝ)
    (normalJacobi : AdmissibleNormalJacobiOn
      (I := I) (M := M) cov htor curve field source last)
    (hwindow : last - source < Real.pi / Real.sqrt curvature) :
    UpperRauchIntegrabilityAt
      (I := I) (M := M) cov htor curve field curvature source last := by
  refine ⟨normalJacobi.self_integrable hmet, ?_, ?_⟩
  · intro first hfirst
    apply fieldAlong_inner_intervalIntegrable
      (I := I) (M := M) curve
        (upperRauchRemainder curvature source curve field)
        (upperRauchRemainder curvature source curve field) hfirst.2
        normalJacobi.curve_continuous
    · intro time _
      exact (normalJacobi.position_regular time).differentiableAt (by norm_num)
    · intro time htime
      have htimeSource : source < time := hfirst.1.trans_le htime.1
      have hmodelPos : 0 < sn curvature (time - source) := by
        apply sn_pos hcurvature (sub_pos.2 htimeSource)
        linarith [htime.2, hwindow]
      exact upperRauchRemainder_fieldAlongDifferentiableAt
        (I := I) (M := M) curve field hcurvature source time
          normalJacobi.curve_continuous
          ((normalJacobi.position_regular time).differentiableAt (by norm_num))
          (normalJacobi.jacobi.2 time
            ⟨hfirst.1.le.trans htime.1, htime.2⟩).1
          (ne_of_gt hmodelPos)
    · intro time htime
      have htimeSource : source < time := hfirst.1.trans_le htime.1
      have hmodelPos : 0 < sn curvature (time - source) := by
        apply sn_pos hcurvature (sub_pos.2 htimeSource)
        linarith [htime.2, hwindow]
      exact upperRauchRemainder_fieldAlongDifferentiableAt
        (I := I) (M := M) curve field hcurvature source time
          normalJacobi.curve_continuous
          ((normalJacobi.position_regular time).differentiableAt (by norm_num))
          (normalJacobi.jacobi.2 time
            ⟨hfirst.1.le.trans htime.1, htime.2⟩).1
          (ne_of_gt hmodelPos)
  · intro first hfirst
    apply ContinuousOn.intervalIntegrable_of_Icc hfirst.2
    intro time htime
    have htimeSource : source < time := hfirst.1.trans_le htime.1
    have hmodelPos : 0 < sn curvature (time - source) := by
      apply sn_pos hcurvature (sub_pos.2 htimeSource)
      linarith [htime.2, hwindow]
    have hfield := (normalJacobi.jacobi.2 time
      ⟨hfirst.1.le.trans htime.1, htime.2⟩).1
    have hposition := (normalJacobi.position_regular time).differentiableAt (by norm_num)
    have hlog := (modelLogDerivative_hasDerivAt hcurvature source time
      (ne_of_gt hmodelPos)).differentiableAt
    have hinnerSelf := (fieldAlong_inner_hasDerivAt
      (I := I) (M := M) curve field field time normalJacobi.curve_continuous
        hposition hfield.1 hfield.1).differentiableAt
    have hinnerDerivative := (fieldAlong_inner_hasDerivAt
      (I := I) (M := M) curve
        (fun current => covariantDerivativeAlong
          (I := I) (M := M) curve field current) field time
        normalJacobi.curve_continuous hposition hfield.2 hfield.1).differentiableAt
    have hfirstTerm := ((differentiableAt_const (c := -curvature)).sub
      (hlog.pow 2)).mul hinnerSelf
    have hsecondTerm := (((differentiableAt_const (c := (2 : ℝ))).mul hlog).mul
      hinnerDerivative)
    exact (hfirstTerm.add hsecondTerm).continuousAt.continuousWithinAt

set_option maxHeartbeats 1000000 in
theorem UpperRauchComparisonAt.logarithmicDerivative
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (source last : ℝ)
    (data : UpperRauchComparisonAt
      (I := I) (M := M) cov htor curve jacobi curvature source last)
    (hwindow : last - source < Real.pi / Real.sqrt curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      sectionalCurvature (I := I) cov htor frame ≤ curvature) :
    deriv (sn curvature) (last - source) /
          sn curvature (last - source) *
        inner ℝ (jacobi last) (jacobi last) ≤
      inner ℝ
        (covariantDerivativeAlong (I := I) (M := M) curve jacobi last)
        (jacobi last) := by
  have hintegrable := UpperRauchIntegrabilityAt.of_geometric
    (I := I) (M := M) cov htor hmet curve jacobi hcurvature source last
      data.normalJacobi hwindow
  exact data.logarithmicDerivative_of_integrability
    (I := I) (M := M) cov htor hmet curve jacobi hcurvature source last
      hintegrable.remainder_square_integrable
      hintegrable.boundary_derivative_integrable hwindow hsectional

set_option maxHeartbeats 1000000 in
theorem UpperRauchComparisonAt.canonical
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    {curvature : ℝ}
    (source last : ℝ) (hsourceLast : source < last)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hvelocityParallel : IsParallelAlong (I := I) (M := M) curve
      (curveVelocity (I := I) curve))
    (hvelocityUnit : ∀ time ∈ Icc source last,
      ‖curveVelocity (I := I) curve time‖ = 1)
    (hjacobi : IsJacobiField (I := I) (M := M) cov htor curve jacobi)
    (hsourceZero : jacobi source = 0)
    (hnormal : ∀ time ∈ Icc source last,
      inner ℝ (jacobi time) (curveVelocity (I := I) curve time) = 0) :
    UpperRauchComparisonAt
      (I := I) (M := M) cov htor curve jacobi curvature source last := by
  let normalJacobi : AdmissibleNormalJacobiOn
      (I := I) (M := M) cov htor curve jacobi source last :=
    AdmissibleNormalJacobiOn.of_geometric
      (I := I) (M := M) cov htor curve jacobi source last hsourceLast
        hgeodesic hcurve hposition hvelocityParallel
        hjacobi hsourceZero hnormal
  exact {
    normalJacobi := normalJacobi
    velocity_unit := hvelocityUnit }

set_option maxHeartbeats 1000000 in
theorem upperRauch_norm_ge
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {source first last : ℝ} (hsourceFirst : source < first)
    (hfirstLast : first ≤ last)
    (hwindow : last - source < Real.pi / Real.sqrt curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      sectionalCurvature (I := I) cov htor frame ≤ curvature)
    (data : ∀ time ∈ Icc first last, UpperRauchComparisonAt
      (I := I) (M := M) cov htor curve jacobi curvature source time) :
    sn curvature (last - source) * ‖jacobi first‖ ≤
      sn curvature (first - source) * ‖jacobi last‖ := by
  apply upperRauch_norm_ge_of_integrability
    (I := I) (M := M) cov htor hmet curve jacobi hcurvature hsourceFirst
      hfirstLast hwindow hsectional data
  · intro time htime
    have hintegrable := UpperRauchIntegrabilityAt.of_geometric
      (I := I) (M := M) cov htor hmet curve jacobi hcurvature source time
        (data time htime).normalJacobi (by linarith [htime.2, hwindow])
    exact hintegrable.remainder_square_integrable
  · intro time htime
    have hintegrable := UpperRauchIntegrabilityAt.of_geometric
      (I := I) (M := M) cov htor hmet curve jacobi hcurvature source time
        (data time htime).normalJacobi (by linarith [htime.2, hwindow])
    exact hintegrable.boundary_derivative_integrable

set_option maxHeartbeats 1000000 in
theorem upperRauch_norm_ge_of_geometric
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {source first last : ℝ} (hsourceFirst : source < first)
    (hfirstLast : first ≤ last)
    (hwindow : last - source < Real.pi / Real.sqrt curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      sectionalCurvature (I := I) cov htor frame ≤ curvature)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hvelocityParallel : IsParallelAlong (I := I) (M := M) curve
      (curveVelocity (I := I) curve))
    (hvelocityUnit : ∀ time ∈ Icc source last,
      ‖curveVelocity (I := I) curve time‖ = 1)
    (hjacobi : IsJacobiField (I := I) (M := M) cov htor curve jacobi)
    (hsourceZero : jacobi source = 0)
    (hnormal : ∀ time ∈ Icc source last,
      inner ℝ (jacobi time) (curveVelocity (I := I) curve time) = 0) :
    sn curvature (last - source) * ‖jacobi first‖ ≤
      sn curvature (first - source) * ‖jacobi last‖ := by
  apply upperRauch_norm_ge
    (I := I) (M := M) cov htor hmet curve jacobi hcurvature hsourceFirst
      hfirstLast hwindow hsectional
  intro time htime
  apply UpperRauchComparisonAt.canonical
    (I := I) (M := M) cov htor curve jacobi source time
      (hsourceFirst.trans_le htime.1) hgeodesic hcurve hposition hvelocityParallel
      (fun current hcurrent => hvelocityUnit current
        ⟨hcurrent.1, hcurrent.2.trans htime.2⟩)
      hjacobi hsourceZero
      (fun current hcurrent => hnormal current
        ⟨hcurrent.1, hcurrent.2.trans htime.2⟩)

set_option maxHeartbeats 3000000 in
theorem lowerRauch_norm_le_of_geometric
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {source first last : ℝ} (hsourceFirst : source < first)
    (hfirstLast : first ≤ last)
    (hwindow : last - source < Real.pi / Real.sqrt curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hvelocityParallel : IsParallelAlong (I := I) (M := M) curve
      (curveVelocity (I := I) curve))
    (hvelocityUnit : ∀ time ∈ Icc source last,
      ‖curveVelocity (I := I) curve time‖ = 1)
    (hjacobi : IsJacobiField (I := I) (M := M) cov htor curve jacobi)
    (hsourceZero : jacobi source = 0)
    (hnormal : ∀ time ∈ Icc source last,
      inner ℝ (jacobi time) (curveVelocity (I := I) curve time) = 0)
    (hfinrank : 0 < Module.finrank ℝ E)
    (times : Set ℝ) (htimesOpen : IsOpen times)
    (hnoConjugate : HasNoConjugateTimesOn
      (I := I) (M := M) cov htor curve source times)
    (hintervalTimes : Ioc source last ⊆ times) :
    sn curvature (first - source) * ‖jacobi last‖ ≤
      sn curvature (last - source) * ‖jacobi first‖ := by
  apply lowerRauch_norm_le
    (I := I) (M := M) cov htor hmet curve jacobi hcurvature hsourceFirst
      hfirstLast hwindow hsectional
  intro time htime
  apply LowerRauchComparisonAt.canonical
    (I := I) (M := M) cov htor hmet curve jacobi hcurvature source time
      (hsourceFirst.trans_le htime.1) hgeodesic hcurve hposition hvelocityParallel
      (fun current hcurrent => hvelocityUnit current
        ⟨hcurrent.1, hcurrent.2.trans htime.2⟩)
      hjacobi hsourceZero
      (fun current hcurrent => hnormal current
        ⟨hcurrent.1, hcurrent.2.trans htime.2⟩)
      hfinrank times htimesOpen hnoConjugate
      (fun current hcurrent => hintervalTimes
        ⟨hcurrent.1, hcurrent.2.trans htime.2⟩)
  linarith [htime.2, hwindow]

theorem hasNoConjugateTimesOn_Ioo_pi_div_two
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (curve : ℝ → M) (source : ℝ)
    (hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hvelocityParallel : IsParallelAlong (I := I) (M := M) curve
      (curveVelocity (I := I) curve))
    (hvelocityUnit : ∀ time, ‖curveVelocity (I := I) curve time‖ = 1) :
    HasNoConjugateTimesOn (I := I) (M := M) cov htor curve source
      (Ioo source (source + Real.pi / 2)) := by
  intro target htarget
  rintro ⟨field, hfieldJacobi, hfieldSource, hfieldTarget, hfieldNonzero⟩
  have hsourceTarget : source < target := htarget.1
  have hnormal := jacobi_fixedEndpoints_normal_of_velocity_parallel
    (I := I) (M := M) cov htor hmet curve field hsourceTarget hcurve hposition
      hfieldJacobi hfieldSource hfieldTarget hvelocityParallel
  have hwindow : target - source < Real.pi / Real.sqrt (4 : ℝ) := by
    rw [show Real.sqrt (4 : ℝ) = 2 by norm_num]
    linarith [htarget.2]
  have hdata (last : ℝ) (hlast : last ∈ Ioc source target) :
      UpperRauchComparisonAt
        (I := I) (M := M) cov htor curve field 4 source last := by
    apply UpperRauchComparisonAt.canonical
      (I := I) (M := M) cov htor curve field source last hlast.1
        hgeodesic hcurve hposition hvelocityParallel
        (fun time _ => hvelocityUnit time) hfieldJacobi hfieldSource
        (fun time htime => hnormal time ⟨htime.1, htime.2.trans hlast.2⟩)
  have hfieldZeroOn : ∀ first ∈ Ioo source target, field first = 0 := by
    intro first hfirst
    have hcomparison := upperRauch_norm_ge
      (I := I) (M := M) cov htor hmet curve field (by norm_num : (0 : ℝ) < 4)
        hfirst.1 hfirst.2.le hwindow
        (sectionalCurvature_le_four (I := I) cov htor hpinch)
        (fun time htime => hdata time
          ⟨hfirst.1.trans_le htime.1, htime.2⟩)
    rw [hfieldTarget, norm_zero, mul_zero] at hcomparison
    have hmodelTarget : 0 < sn 4 (target - source) :=
      sn_pos (by norm_num) (sub_pos.2 hsourceTarget) hwindow
    have hnorm : ‖field first‖ = 0 := by
      have hnonnegative := norm_nonneg (field first)
      nlinarith
    exact norm_eq_zero.mp hnorm
  let midpoint := (source + target) / 2
  have hmidpoint : midpoint ∈ Ioo source target := by
    dsimp only [midpoint]
    constructor <;> linarith
  have hfieldNear : field =ᶠ[𝓝 midpoint] (fun _ => 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds hmidpoint] with time htime
    exact hfieldZeroOn time htime
  have hfieldMidpoint : field midpoint = 0 := hfieldNear.self_of_nhds
  have hfieldDerivativeMidpoint :
      covariantDerivativeAlong (I := I) (M := M) curve field midpoint = 0 := by
    rw [covariantDerivativeAlong_congr_of_eventuallyEq
      (I := I) (M := M) curve field (fun _ => 0) midpoint hfieldNear]
    exact covariantDerivativeAlong_zero
      (I := I) (M := M) curve midpoint hcurve.continuousAt
  have hzeroJacobi := zeroField_isJacobiField
    (I := I) (M := M) cov htor curve hgeodesic hcurve hposition
  have hfieldEqZero := jacobiField_unique
    (I := I) (M := M) cov htor hmet curve midpoint hcurve hposition
      field (fun _ => 0) hfieldJacobi hzeroJacobi hfieldMidpoint (by
        rw [hfieldDerivativeMidpoint]
        exact (covariantDerivativeAlong_zero
          (I := I) (M := M) curve midpoint hcurve.continuousAt).symm)
  exact hfieldNonzero hfieldEqZero

set_option maxHeartbeats 3000000 in
theorem localWeakHingeJacobiInequality
    [RegularSpace M] [SigmaCompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    {source first last : ℝ} (hsourceFirst : source < first)
    (hfirstLast : first ≤ last)
    (hlast : last < source + Real.pi / 2)
    (hwindow : last - source < Real.pi /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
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
    sn (pinchingConstant (I := I) hdim cov htor) (first - source) *
        ‖jacobi last‖ ≤
      sn (pinchingConstant (I := I) hdim cov htor) (last - source) *
        ‖jacobi first‖ := by
  have hcurvature : 0 < pinchingConstant (I := I) hdim cov htor := by
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hfinrank : 0 < Module.finrank ℝ E := by
    omega
  let times := Ioo source (source + Real.pi / 2)
  have htimesOpen : IsOpen times := isOpen_Ioo
  have hnoConjugate : HasNoConjugateTimesOn
      (I := I) (M := M) cov htor curve source times :=
    hasNoConjugateTimesOn_Ioo_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch curve source hgeodesic
        hcurve hposition hvelocityParallel hvelocityUnit
  apply lowerRauch_norm_le_of_geometric
    (I := I) (M := M) cov htor hmet curve jacobi hcurvature
      hsourceFirst hfirstLast hwindow
      (pinchingConstant_le_sectionalCurvature (I := I) hdim cov htor)
      hgeodesic hcurve hposition hvelocityParallel
      (fun time _ => hvelocityUnit time) hjacobi hsourceZero hnormal
      hfinrank times htimesOpen hnoConjugate
  intro time htime
  exact ⟨htime.1, htime.2.trans_lt hlast⟩

set_option maxHeartbeats 3000000 in
theorem localWeakRadialGeodesicTangentInequality
    [RegularSpace M] [SigmaCompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (tangent direction : TangentSpace I p)
    (htangentUnit : ‖tangent‖ = 1)
    (horthogonal : inner ℝ direction tangent = 0)
    {first last : ℝ} (hfirst : 0 < first) (hfirstLast : first ≤ last)
    (hlast : last < Real.pi / 2)
    (hwindow : last < Real.pi /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor)) :
    sn (pinchingConstant (I := I) hdim cov htor) first *
        ‖geodesicTimeTangentMap (I := I) (M := M) p tangent last direction‖ ≤
      sn (pinchingConstant (I := I) hdim cov htor) last *
        ‖geodesicTimeTangentMap (I := I) (M := M) p tangent first direction‖ := by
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
  have hvelocityUnit : ∀ time, ‖curveVelocity (I := I) curve time‖ = 1 := by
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
  have hcomparison := localWeakHingeJacobiInequality
    (I := I) (M := M) hdim cov htor hmet hpinch curve jacobi hfirst
      hfirstLast (by simpa using hlast) (by simpa using hwindow) hgeodesic
      hcurve hposition hparallel hvelocityUnit hjacobi hsourceZero hnormal
  simpa only [sub_zero, jacobi, geodesicVelocityVariation] using hcomparison

omit [CompleteSpace E] in
theorem mfderiv_expMap_endpointSweep
    (p : M) (tangentPath : ℝ → TangentSpace I p) (parameter : ℝ)
    (hpath : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p)
      tangentPath parameter) :
    mfderiv 𝓘(ℝ, ℝ) I
        (fun current => expMap (I := I) (M := M) p (tangentPath current))
        parameter 1 =
      expMapTangentMap (I := I) (M := M) p (tangentPath parameter)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p)
          tangentPath parameter 1) := by
  let exponential : TangentSpace I p → M := fun tangent =>
    expMap (I := I) (M := M) p tangent
  have hexponential : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I exponential
      (tangentPath parameter) :=
    (expMapFiber_contMDiff_two (I := I) (M := M) p
      (tangentPath parameter)).mdifferentiableAt (by norm_num)
  have hcomp := mfderiv_comp_apply parameter hexponential hpath (1 : ℝ)
  have hfunctions : exponential ∘ tangentPath =
      fun current => expMap (I := I) (M := M) p (tangentPath current) := rfl
  rw [mfderiv_congr hfunctions] at hcomp
  exact hcomp

omit [CompleteSpace E] in
theorem mfderiv_geodesic_endpointSweep
    (p : M) (directionPath : ℝ → TangentSpace I p)
    (radius parameter : ℝ)
    (hpath : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p)
      directionPath parameter) :
    mfderiv 𝓘(ℝ, ℝ) I
        (fun current => geodesic (I := I) (M := M) p
          (directionPath current) radius) parameter 1 =
      geodesicTimeTangentMap (I := I) (M := M) p
        (directionPath parameter) radius
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p)
          directionPath parameter 1) := by
  let endpoint : TangentSpace I p → M := fun tangent =>
    geodesic (I := I) (M := M) p tangent radius
  have hendpoint : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I endpoint
      (directionPath parameter) :=
    (geodesic_fixedTime_contMDiffAt_two
      (I := I) (M := M) p (directionPath parameter) radius).mdifferentiableAt
        (by norm_num)
  have hcomp := mfderiv_comp_apply parameter hendpoint hpath (1 : ℝ)
  have hfunctions : endpoint ∘ directionPath =
      fun current => geodesic (I := I) (M := M) p
        (directionPath current) radius := rfl
  rw [mfderiv_congr hfunctions] at hcomp
  exact hcomp

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem mfderiv_modelWithCornersSelf_apply_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (function : ℝ → V) (time : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) function time 1 = deriv function time := by
  have hmfderiv := @mfderiv_eq_fderiv ℝ _ ℝ _ _ V _ _ function time
  exact (congrArg (fun derivative => derivative 1) hmfderiv).trans
    (@fderiv_apply_one_eq_deriv ℝ _ V _ _ function time)

noncomputable def orthonormalCirclePath
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first second : V) (time : ℝ) : V :=
  Real.cos time • first + Real.sin time • second

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
@[simp] theorem orthonormalCirclePath_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first second : V) :
    orthonormalCirclePath first second 0 = first := by
  simp [orthonormalCirclePath]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem orthonormalCirclePath_contDiff
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first second : V) :
    ContDiff ℝ ∞ (orthonormalCirclePath first second) := by
  exact (Real.contDiff_cos.smul_const first).add
    (Real.contDiff_sin.smul_const second)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem hasDerivAt_orthonormalCirclePath
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first second : V) (time : ℝ) :
    HasDerivAt (orthonormalCirclePath first second)
      ((-Real.sin time) • first + Real.cos time • second) time := by
  exact (Real.hasDerivAt_cos time).smul_const first |>.add
    ((Real.hasDerivAt_sin time).smul_const second)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem mfderiv_orthonormalCirclePath
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first second : V) (time : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V)
        (orthonormalCirclePath first second) time 1 =
      (-Real.sin time) • first + Real.cos time • second := by
  rw [mfderiv_modelWithCornersSelf_apply_one,
    (hasDerivAt_orthonormalCirclePath first second time).deriv]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
@[simp] theorem orthonormalCirclePath_norm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {first second : V} (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (horthogonal : inner ℝ first second = 0) (time : ℝ) :
    ‖orthonormalCirclePath first second time‖ = 1 := by
  have hfirstInner : inner ℝ first first = 1 := by
    rw [real_inner_self_eq_norm_sq, hfirst]
    norm_num
  have hsecondInner : inner ℝ second second = 1 := by
    rw [real_inner_self_eq_norm_sq, hsecond]
    norm_num
  have horthogonal' : inner ℝ second first = 0 := by
    rw [real_inner_comm, horthogonal]
  have hinnerPath : inner ℝ
      (orthonormalCirclePath first second time)
      (orthonormalCirclePath first second time) = 1 := by
    simp only [orthonormalCirclePath, inner_add_left, inner_add_right,
      real_inner_smul_left, inner_smul_right, hfirstInner, hsecondInner,
      horthogonal, horthogonal', mul_zero, add_zero, zero_add, mul_one]
    nlinarith [Real.sin_sq_add_cos_sq time]
  rw [norm_eq_sqrt_real_inner, hinnerPath, Real.sqrt_one]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
set_option backward.isDefEq.respectTransparency false in
@[simp] theorem orthonormalCirclePath_mfderiv_inner_self
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {first second : V} (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (horthogonal : inner ℝ first second = 0) (time : ℝ) :
    inner ℝ
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V)
          (orthonormalCirclePath first second) time 1)
        (orthonormalCirclePath first second time) = 0 := by
  have hfirstInner : inner ℝ first first = 1 := by
    rw [real_inner_self_eq_norm_sq, hfirst]
    norm_num
  have hsecondInner : inner ℝ second second = 1 := by
    rw [real_inner_self_eq_norm_sq, hsecond]
    norm_num
  have horthogonal' : inner ℝ second first = 0 := by
    rw [real_inner_comm, horthogonal]
  rw [mfderiv_orthonormalCirclePath]
  simp only [orthonormalCirclePath, inner_add_left, inner_add_right,
    real_inner_smul_left, inner_smul_right, hfirstInner, hsecondInner,
    horthogonal, horthogonal', mul_zero, add_zero, zero_add, mul_one]
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
set_option backward.isDefEq.respectTransparency false in
@[simp] theorem orthonormalCirclePath_mfderiv_norm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {first second : V} (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (horthogonal : inner ℝ first second = 0) (time : ℝ) :
    ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V)
      (orthonormalCirclePath first second) time 1‖ = 1 := by
  rw [mfderiv_orthonormalCirclePath, norm_tangentSpace_vectorSpace]
  have hnegativeFirst : ‖-first‖ = 1 := by
    rw [norm_neg, hfirst]
  have hnegativeOrthogonal : inner ℝ second (-first) = 0 := by
    rw [inner_neg_right, real_inner_comm, horthogonal, neg_zero]
  have hpath := orthonormalCirclePath_norm
    hsecond hnegativeFirst hnegativeOrthogonal time
  have hpath' : ‖-Real.sin time • first + Real.cos time • second‖ = 1 := by
    simpa only [orthonormalCirclePath, smul_neg, neg_smul, add_comm] using hpath
  exact hpath'

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [I.Boundaryless] in
theorem fieldAlong_norm_div_tendsto_of_coordinate_hasDerivAt
    (p : M) (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (derivative : E) (hcurve : Continuous curve) (hcurveZero : curve 0 = p)
    (hfieldZero : field 0 = 0)
    (hcoordinate : HasDerivAt
      (fieldAlongCoordinate (I := I) p curve field) derivative 0) :
    Tendsto (fun time => ‖field time‖ / time) (𝓝[>] (0 : ℝ))
      (𝓝 ‖(trivializationAt E (TangentSpace I) p).symm p derivative‖) := by
  let trivialization := trivializationAt E (TangentSpace I) p
  let coordinate := fieldAlongCoordinate (I := I) p curve field
  have hbase : p ∈ trivialization.baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) p
  have hcoordinateZero : coordinate 0 = 0 := by
    dsimp only [coordinate, fieldAlongCoordinate]
    rw [hfieldZero, hcurveZero]
    have happly := trivialization.linearMapAt_apply (R := ℝ)
      (b := p) (0 : TangentSpace I p)
    rw [if_pos hbase] at happly
    exact happly.symm.trans (map_zero (trivialization.linearMapAt ℝ p))
  change HasDerivAt coordinate derivative 0 at hcoordinate
  have hslope : Tendsto (fun time => time⁻¹ • coordinate time)
      (𝓝[>] (0 : ℝ)) (𝓝 derivative) := by
    have hslope' := hcoordinate.tendsto_slope_zero_right
    simpa only [zero_add, hcoordinateZero, sub_zero] using hslope'
  have hcurveLimit : Tendsto curve (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    rw [← hcurveZero]
    exact hcurve.continuousAt.mono_left inf_le_left
  have hinput : Tendsto (fun time => (curve time, time⁻¹ • coordinate time))
      (𝓝[>] (0 : ℝ)) (𝓝 (p, derivative)) :=
    hcurveLimit.prodMk_nhds hslope
  have htarget : (p, derivative) ∈ trivialization.baseSet ×ˢ (Set.univ : Set E) :=
    ⟨hbase, Set.mem_univ derivative⟩
  have htargetNhd : trivialization.baseSet ×ˢ (Set.univ : Set E) ∈
      𝓝 (p, derivative) :=
    (trivialization.open_baseSet.prod isOpen_univ).mem_nhds htarget
  have hsymmContinuous : ContinuousAt
      (fun input : M × E =>
        (⟨input.1, trivialization.symm input.1 input.2⟩ : TangentBundle I M))
      (p, derivative) :=
    (trivialization.continuousOn_symm (p, derivative) htarget).continuousAt
      htargetNhd
  have hstate : Tendsto
      (fun time =>
        (⟨curve time,
          trivialization.symm (curve time) (time⁻¹ • coordinate time)⟩ :
            TangentBundle I M))
      (𝓝[>] (0 : ℝ))
      (𝓝 (⟨p, trivialization.symm p derivative⟩ : TangentBundle I M)) :=
    hsymmContinuous.tendsto.comp hinput
  have hnorm := (tangentNorm_continuous (I := I) (M := M)).continuousAt.tendsto.comp hstate
  apply hnorm.congr'
  have hbaseNhd : trivialization.baseSet ∈ 𝓝 p :=
    trivialization.open_baseSet.mem_nhds hbase
  have heventualBase : ∀ᶠ time in 𝓝[>] (0 : ℝ),
      curve time ∈ trivialization.baseSet :=
    (hcurve.continuousAt.eventually (by
      rw [hcurveZero]
      exact (show ∀ᶠ point in 𝓝 p, point ∈ trivialization.baseSet from hbaseNhd))).filter_mono
        inf_le_left
  filter_upwards [eventually_mem_nhdsWithin, heventualBase] with time htime htimeBase
  change ‖trivialization.symm (curve time) (time⁻¹ • coordinate time)‖ =
    ‖field time‖ / time
  rw [← trivialization.symmL_apply (R := ℝ) htimeBase, map_smul]
  have hcoordinateApply : coordinate time =
      trivialization.continuousLinearMapAt ℝ (curve time) (field time) := by
    dsimp only [coordinate, fieldAlongCoordinate]
    have happly := trivialization.linearMapAt_apply (R := ℝ)
      (b := curve time) (field time)
    rw [if_pos htimeBase] at happly
    exact happly.symm.trans (congrFun
      (trivialization.continuousLinearMapAt_apply ℝ (curve time))
      (field time)).symm
  rw [hcoordinateApply,
    trivialization.symmL_continuousLinearMapAt htimeBase, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos htime, div_eq_inv_mul]

set_option maxHeartbeats 1000000 in
theorem geodesicVelocityVariation_norm_div_tendsto_zero_right
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (velocity initialDerivative : TangentSpace I p) :
    Tendsto (fun time =>
      ‖geodesicVelocityVariation
        (I := I) (M := M) p velocity initialDerivative time‖ / time)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖initialDerivative‖) := by
  let curve := geodesic (I := I) (M := M) p velocity
  let field := geodesicVelocityVariation
    (I := I) (M := M) p velocity initialDerivative
  let trivialization := trivializationAt E (TangentSpace I) p
  let coordinate := fieldAlongCoordinate (I := I) p curve field
  let derivative := (trivialization ⟨p, initialDerivative⟩).2
  have hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) p velocity
  have hcurveZero : curve 0 = p := by
    simp only [curve, geodesic, globalGeodesicOrbit_initial]
  have hfieldZero : field 0 = 0 :=
    geodesicVelocityVariation_zero
      (I := I) (M := M) p velocity initialDerivative
  have hsource : curve 0 ∈ (extChartAt I p).source := by
    rw [hcurveZero]
    exact mem_extChartAt_source p
  have hposition : DifferentiableAt ℝ
      (curveCoordinate (I := I) p curve) 0 := by
    have hposition' := geodesic_curveCoordinate_contDiffAt_two
      (I := I) (M := M) p velocity 0
    simpa only [curve, geodesic, globalGeodesicOrbit_initial] using
      hposition'.differentiableAt (by norm_num)
  have hcurveDifferentiable : CurveDifferentiableAt (I := I) curve 0 :=
    ⟨hcurve.continuousAt, p, hsource, hposition⟩
  have hfieldDifferentiable : FieldAlongDifferentiableAt
      (I := I) curve field 0 := by
    have hjacobi := geodesicVelocityVariation_isJacobiField
      (I := I) (M := M) cov htor hmet p velocity initialDerivative
    exact (hjacobi.2 0 (Set.mem_univ 0)).1.1
  have hcoordinateDifferentiable : DifferentiableAt ℝ coordinate 0 := by
    change DifferentiableAt ℝ
      (fieldAlongCoordinate (I := I) p curve field) 0
    exact (fieldAlongDifferentiableAt_iff_inChart
      (I := I) p curve field 0 hcurve hsource hcurveDifferentiable).mp
        hfieldDifferentiable
  have hcoordinateZero : coordinate 0 = 0 := by
    dsimp only [coordinate, fieldAlongCoordinate]
    rw [hfieldZero, hcurveZero]
    have hbase : p ∈ trivialization.baseSet :=
      mem_baseSet_trivializationAt E (TangentSpace I) p
    have happly := trivialization.linearMapAt_apply (R := ℝ)
      (b := p) (0 : TangentSpace I p)
    rw [if_pos hbase] at happly
    exact happly.symm.trans (map_zero (trivialization.linearMapAt ℝ p))
  have hformula := fieldAlongCoordinate_covariantDerivativeAlong
    (I := I) (M := M) p curve field 0 hcurve hsource hposition
      (by
        change DifferentiableAt ℝ coordinate 0
        exact hcoordinateDifferentiable)
  have hcovariant := geodesicVelocityVariation_covariantDerivative_zero
    (I := I) (M := M) cov htor hmet p velocity initialDerivative
  change covariantDerivativeAlong (I := I) (M := M) curve field 0 =
    initialDerivative at hcovariant
  have hleft : fieldAlongCoordinate (I := I) p curve
      (fun time => covariantDerivativeAlong
        (I := I) (M := M) curve field time) 0 = derivative := by
    dsimp only [fieldAlongCoordinate, derivative, trivialization]
    rw [hcurveZero, hcovariant]
  have hderivative : deriv coordinate 0 = derivative := by
    change fieldAlongCoordinate (I := I) p curve
        (fun time => covariantDerivativeAlong
          (I := I) (M := M) curve field time) 0 = _ at hformula
    rw [hleft] at hformula
    change derivative = covariantCoordinateDerivative (I := I) (M := M) p
      (curveCoordinate (I := I) p curve 0)
      (deriv (curveCoordinate (I := I) p curve) 0)
      (coordinate 0) (deriv coordinate 0) at hformula
    change coordinate 0 = 0 at hcoordinateZero
    rw [hcoordinateZero] at hformula
    simp only [covariantCoordinateDerivative, map_zero, add_zero] at hformula
    exact hformula.symm
  have hcoordinate : HasDerivAt coordinate derivative 0 := by
    rw [← hderivative]
    exact hcoordinateDifferentiable.hasDerivAt
  have hlimit := fieldAlong_norm_div_tendsto_of_coordinate_hasDerivAt
    (I := I) (M := M) p curve field derivative hcurve hcurveZero hfieldZero
      (by
        change HasDerivAt coordinate derivative 0
        exact hcoordinate)
  have htarget : (trivializationAt E (TangentSpace I) p).symm p derivative =
      initialDerivative := by
    dsimp only [derivative, trivialization]
    exact (trivializationAt E (TangentSpace I) p).symm_apply_apply_mk
      (mem_baseSet_trivializationAt E (TangentSpace I) p) initialDerivative
  rw [htarget] at hlimit
  change Tendsto (fun time => ‖field time‖ / time) (𝓝[>] (0 : ℝ))
    (𝓝 ‖initialDerivative‖)
  exact hlimit

set_option maxHeartbeats 4000000 in
theorem localWeakRadialGeodesicTangent_le_model
    [RegularSpace M] [SigmaCompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (tangent direction : TangentSpace I p)
    (htangentUnit : ‖tangent‖ = 1)
    (horthogonal : inner ℝ direction tangent = 0)
    {last : ℝ} (hlastNonnegative : 0 ≤ last)
    (hlast : last < Real.pi / 2)
    (hwindow : last < Real.pi /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor)) :
    ‖geodesicTimeTangentMap (I := I) (M := M) p tangent last direction‖ ≤
      sn (pinchingConstant (I := I) hdim cov htor) last * ‖direction‖ := by
  rcases hlastNonnegative.eq_or_lt with rfl | hlastPositive
  · change ‖geodesicVelocityVariation
      (I := I) (M := M) p tangent direction 0‖ ≤ _
    simp
  let curvature := pinchingConstant (I := I) hdim cov htor
  let field := geodesicVelocityVariation
    (I := I) (M := M) p tangent direction
  let endpointNorm := ‖geodesicTimeTangentMap
    (I := I) (M := M) p tangent last direction‖
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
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
    have hraw := localWeakRadialGeodesicTangentInequality
      (I := I) (M := M) hdim cov htor hmet hpinch p tangent direction
        htangentUnit horthogonal hfirstPositive hfirstLast.le hlast hwindow
    change sn curvature first * endpointNorm ≤
      sn curvature last * ‖field first‖ at hraw
    calc
      (sn curvature first / first) * endpointNorm =
          (sn curvature first * endpointNorm) / first := by ring
      _ ≤ (sn curvature last * ‖field first‖) / first :=
        (div_le_div_iff_of_pos_right hfirstPositive).2 hraw
      _ = sn curvature last * (‖field first‖ / first) := by ring
  exact le_of_tendsto_of_tendsto hleftLimit hrightLimit hcomparison

omit [CompleteSpace E] in
theorem mfderiv_geodesic_apply_one_eq_curveVelocity
    (p : M) (velocity : TangentSpace I p) (time : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I
        (geodesic (I := I) (M := M) p velocity) time 1 =
      curveVelocity (I := I)
        (geodesic (I := I) (M := M) p velocity) time := by
  let curve := geodesic (I := I) (M := M) p velocity
  have hcurveDifferentiable : MDifferentiableAt 𝓘(ℝ, ℝ) I curve time := by
    have hcont : ContMDiffAt 𝓘(ℝ, ℝ) I 2 curve time := by
      rw [contMDiffAt_iff_target]
      refine ⟨(geodesic_continuous
        (I := I) (M := M) p velocity).continuousAt, ?_⟩
      exact (geodesic_curveCoordinate_contDiffAt_two
        (I := I) (M := M) p velocity time).contMDiffAt
    exact hcont.mdifferentiableAt (by norm_num)
  have hderivative := mfderiv_eq_modelToTangent_fderiv_chart
    (I := I) (geodesic (I := I) (M := M) p velocity time)
      (geodesic (I := I) (M := M) p velocity) time 1 hcurveDifferentiable
      (mem_extChartAt_source
        (geodesic (I := I) (M := M) p velocity time))
  calc
    mfderiv 𝓘(ℝ, ℝ) I curve time 1 =
        Submission.GeodesicODE.modelToTangent I (curve time) (curve time)
          (fderiv ℝ (fun current => extChartAt I (curve time) (curve current))
            time 1) := hderivative
    _ = curveVelocity (I := I) curve time := by
      unfold curveVelocity curveCoordinate
      rw [fderiv_apply_one_eq_deriv]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem mfderiv_apply_one_eq_curveVelocity_of_contMDiffAt
    (curve : ℝ → M) (time : ℝ)
    (hcurve : ContMDiffAt 𝓘(ℝ, ℝ) I 1 curve time) :
    mfderiv 𝓘(ℝ, ℝ) I curve time 1 =
      curveVelocity (I := I) curve time := by
  have hderivative := mfderiv_eq_modelToTangent_fderiv_chart
    (I := I) (curve time) curve time 1
      (hcurve.mdifferentiableAt (by norm_num))
      (mem_extChartAt_source (curve time))
  calc
    mfderiv 𝓘(ℝ, ℝ) I curve time 1 =
        Submission.GeodesicODE.modelToTangent I (curve time) (curve time)
          (fderiv ℝ (fun current => extChartAt I (curve time) (curve current))
            time 1) := hderivative
    _ = curveVelocity (I := I) curve time := by
      unfold curveVelocity curveCoordinate
      rw [fderiv_apply_one_eq_deriv]

theorem continuous_speed_sq_integral_lower_bound
    (speed : ℝ → ℝ) {first last endpointDistance : ℝ}
    (hfirstLast : first < last) (hspeed : Continuous speed)
    (hdistanceLength : endpointDistance ≤ ∫ time in first..last, speed time)
    (hdistanceNonnegative : 0 ≤ endpointDistance) :
    endpointDistance ^ 2 / (last - first) ≤
      ∫ time in first..last, speed time ^ 2 := by
  let duration := last - first
  let slope := endpointDistance / duration
  have hduration : 0 < duration := sub_pos.mpr hfirstLast
  have hspeedIntegrable : IntervalIntegrable speed volume first last :=
    hspeed.continuousOn.intervalIntegrable
  have hspeedSqIntegrable : IntervalIntegrable (fun time => speed time ^ 2)
      volume first last :=
    (hspeed.pow 2).continuousOn.intervalIntegrable
  have hsquareNonnegative :
      0 ≤ ∫ time in first..last, (speed time - slope) ^ 2 :=
    intervalIntegral.integral_nonneg hfirstLast.le fun time _ => sq_nonneg _
  have hsquareExpansion :
      (∫ time in first..last, (speed time - slope) ^ 2) =
        (∫ time in first..last, speed time ^ 2) -
          2 * slope * (∫ time in first..last, speed time) +
            slope ^ 2 * duration := by
    calc
      (∫ time in first..last, (speed time - slope) ^ 2) =
          ∫ time in first..last,
            (speed time ^ 2 - 2 * slope * speed time + slope ^ 2) := by
              apply intervalIntegral.integral_congr
              intro time _
              ring
      _ = (∫ time in first..last, speed time ^ 2) -
          2 * slope * (∫ time in first..last, speed time) +
            slope ^ 2 * duration := by
              rw [intervalIntegral.integral_add
                (hspeedSqIntegrable.sub
                  (hspeedIntegrable.const_mul (2 * slope)))
                intervalIntegrable_const,
                intervalIntegral.integral_sub hspeedSqIntegrable
                  (hspeedIntegrable.const_mul (2 * slope))]
              simp only [intervalIntegral.integral_const_mul,
                intervalIntegral.integral_const]
              dsimp only [duration]
              ring
  rw [hsquareExpansion] at hsquareNonnegative
  dsimp only [slope] at hsquareNonnegative
  have hscaledLength :
      2 * (endpointDistance / duration) * endpointDistance ≤
        2 * (endpointDistance / duration) *
          (∫ time in first..last, speed time) := by
    exact mul_le_mul_of_nonneg_left hdistanceLength
      (mul_nonneg (by norm_num) (div_nonneg hdistanceNonnegative hduration.le))
  calc
    endpointDistance ^ 2 / (last - first) =
        2 * (endpointDistance / (last - first)) * endpointDistance -
          (endpointDistance / (last - first)) ^ 2 * (last - first) := by
            field_simp [hduration.ne']; ring
    _ ≤ 2 * (endpointDistance / (last - first)) *
          (∫ time in first..last, speed time) -
        (endpointDistance / (last - first)) ^ 2 * (last - first) :=
          sub_le_sub_right hscaledLength _
    _ ≤ ∫ time in first..last, speed time ^ 2 := by linarith

noncomputable def fieldGeodesicVariationSpeed
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (parameter time : ℝ) : ℝ :=
  ‖fieldGeodesicVariationVelocity
    (I := I) (M := M) curve field time parameter‖

omit [CompleteSpace E] in
theorem fieldGeodesicVariation_contMDiff_two
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (parameter : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) I 2
      (fun time => fieldGeodesicVariation
        (I := I) (M := M) curve field parameter time) := by
  let state : ℝ → TangentBundle I M := fun time => ⟨curve time, field time⟩
  let input : ℝ → TangentBundle I M × ℝ := fun time => (state time, parameter)
  have hinput : ContMDiff 𝓘(ℝ, ℝ) (I.tangent.prod 𝓘(ℝ, ℝ)) 2 input :=
    hstate.prodMk contMDiff_const
  have hflow := (globalGeodesicFlow_contMDiff_two
    (I := I) (M := M)).comp hinput
  have hbase := (Bundle.contMDiff_proj
    (n := 2) (TangentSpace I)).comp hflow
  simpa only [fieldGeodesicVariation, geodesic, globalGeodesicFlow,
    Function.comp_def, input, state] using hbase

omit [CompleteSpace E] in
theorem fieldGeodesicVariation_joint_contMDiff_two
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 2
      (fun point : ℝ × ℝ =>
        fieldGeodesicVariation
          (I := I) (M := M) curve field point.1 point.2) := by
  let state : ℝ → TangentBundle I M := fun time => ⟨curve time, field time⟩
  let input : ℝ × ℝ → TangentBundle I M × ℝ := fun point =>
    (state point.2, point.1)
  have hinput : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (I.tangent.prod 𝓘(ℝ, ℝ)) 2 input :=
    (hstate.comp contMDiff_snd).prodMk contMDiff_fst
  have hflow := (globalGeodesicFlow_contMDiff_two
    (I := I) (M := M)).comp hinput
  have hbase := (Bundle.contMDiff_proj
    (n := 2) (TangentSpace I)).comp hflow
  simpa only [fieldGeodesicVariation, geodesic, globalGeodesicFlow,
    Function.comp_def, input, state] using hbase

omit [CompleteSpace E] in
set_option backward.isDefEq.respectTransparency false in
theorem fieldGeodesicVariationSpeed_continuous
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (parameter : ℝ) :
    Continuous (fieldGeodesicVariationSpeed
      (I := I) (M := M) curve field parameter) := by
  let varied : ℝ → M := fun time =>
    fieldGeodesicVariation (I := I) (M := M) curve field parameter time
  let sourceStatePath : ℝ → TangentBundle 𝓘(ℝ, ℝ) ℝ := fun time =>
    ⟨time, (1 : ℝ)⟩
  have hsourceStatePath : Continuous sourceStatePath := by
    have hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1
        sourceStatePath := by
      rw [contMDiff_vectorSpace_iff_contDiff]
      exact contDiff_const
    exact hsmooth.continuous
  have hvariedSmooth : ContMDiff 𝓘(ℝ, ℝ) I 2 varied :=
    fieldGeodesicVariation_contMDiff_two
      (I := I) (M := M) curve field hstate parameter
  have htangentMap : Continuous
      (tangentMap 𝓘(ℝ, ℝ) I varied) :=
    hvariedSmooth.continuous_tangentMap (by norm_num)
  have hnorm : Continuous (fun time =>
      ‖(tangentMap 𝓘(ℝ, ℝ) I varied (sourceStatePath time)).2‖) :=
    (tangentNorm_continuous (I := I) (M := M)).comp
      (htangentMap.comp hsourceStatePath)
  apply hnorm.congr
  intro time
  unfold fieldGeodesicVariationSpeed
  change ‖mfderiv 𝓘(ℝ, ℝ) I varied time 1‖ = _
  rw [mfderiv_apply_one_eq_curveVelocity_of_contMDiffAt
    (I := I) varied time ((hvariedSmooth.of_le (by norm_num)) time)]
  rfl

omit [CompleteSpace E] in
theorem fieldGeodesicVariation_distance_le_integral_speed
    [MetricSpace M] [IsRiemannianManifold I M]
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first < last)
    (hfieldFirst : field first = 0) (hfieldLast : field last = 0)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (parameter : ℝ) :
    dist (curve first) (curve last) ≤
      ∫ time in first..last,
        fieldGeodesicVariationSpeed
          (I := I) (M := M) curve field parameter time := by
  let varied : ℝ → M := fun time =>
    fieldGeodesicVariation (I := I) (M := M) curve field parameter time
  let speed := fieldGeodesicVariationSpeed
    (I := I) (M := M) curve field parameter
  have hvariedSmooth : ContMDiff 𝓘(ℝ, ℝ) I 2 varied :=
    fieldGeodesicVariation_contMDiff_two
      (I := I) (M := M) curve field hstate parameter
  have hspeedContinuous : Continuous speed :=
    fieldGeodesicVariationSpeed_continuous
      (I := I) (M := M) curve field hstate parameter
  have hspeedDerivative : ∀ time,
      ‖mfderiv 𝓘(ℝ, ℝ) I varied time 1‖ = speed time := by
    intro time
    rw [mfderiv_apply_one_eq_curveVelocity_of_contMDiffAt
      (I := I) varied time ((hvariedSmooth.of_le (by norm_num)) time)]
    rfl
  have hpathLength : Manifold.pathELength I varied first last =
      ENNReal.ofReal (∫ time in first..last, speed time) := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    have hspeedIntegrableOn : IntegrableOn speed (Icc first last) :=
      hspeedContinuous.continuousOn.integrableOn_Icc
    calc
      (∫⁻ time in Icc first last,
          ‖mfderiv 𝓘(ℝ, ℝ) I varied time 1‖ₑ) =
          ∫⁻ time in Icc first last, ‖speed time‖ₑ := by
            apply setLIntegral_congr_fun measurableSet_Icc
            intro time _
            change ‖mfderiv 𝓘(ℝ, ℝ) I varied time 1‖ₑ = ‖speed time‖ₑ
            rw [← ofReal_norm, ← ofReal_norm, hspeedDerivative]
            apply congrArg ENNReal.ofReal
            exact (Real.norm_of_nonneg (by
              dsimp only [speed, fieldGeodesicVariationSpeed]
              exact norm_nonneg _)).symm
      _ = ENNReal.ofReal (∫ time in Icc first last, speed time) := by
            rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm
              hspeedIntegrableOn]
            apply congrArg ENNReal.ofReal
            exact setIntegral_congr_fun measurableSet_Icc fun time _ =>
              Real.norm_of_nonneg (norm_nonneg _)
      _ = ENNReal.ofReal (∫ time in first..last, speed time) := by
            rw [intervalIntegral.integral_of_le hfirstLast.le,
              ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hlength := Manifold.riemannianEDist_le_pathELength
    (I := I) (x := curve first) (y := curve last)
    ((hvariedSmooth.of_le (by norm_num)).contMDiffOn)
    (fieldGeodesicVariation_fixed_of_field_eq_zero
      (I := I) (M := M) curve field first hfieldFirst parameter)
    (fieldGeodesicVariation_fixed_of_field_eq_zero
      (I := I) (M := M) curve field last hfieldLast parameter)
    hfirstLast.le
  have hspeedIntegralNonnegative : 0 ≤ ∫ time in first..last, speed time :=
    intervalIntegral.integral_nonneg hfirstLast.le fun time _ => norm_nonneg _
  rw [← IsRiemannianManifold.out, edist_dist, hpathLength] at hlength
  exact (ENNReal.ofReal_le_ofReal_iff hspeedIntegralNonnegative).mp hlength

omit [CompleteSpace E] in
theorem fieldGeodesicVariationEnergy_eq_integral_speed_sq
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (first last parameter : ℝ) :
    fieldGeodesicVariationEnergy
        (I := I) (M := M) curve field first last parameter =
      (2 : ℝ)⁻¹ * ∫ time in first..last,
        fieldGeodesicVariationSpeed
          (I := I) (M := M) curve field parameter time ^ 2 := by
  unfold fieldGeodesicVariationEnergy
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro time _
  unfold fieldGeodesicVariationEnergyDensity fieldGeodesicVariationSpeed
  rw [real_inner_self_eq_norm_sq]

omit [CompleteSpace E] in
theorem fieldGeodesicVariationEnergy_lower_bound
    [MetricSpace M] [IsRiemannianManifold I M]
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    {first last : ℝ} (hfirstLast : first < last)
    (hfieldFirst : field first = 0) (hfieldLast : field last = 0)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)))
    (parameter : ℝ) :
    dist (curve first) (curve last) ^ 2 / (2 * (last - first)) ≤
      fieldGeodesicVariationEnergy
        (I := I) (M := M) curve field first last parameter := by
  let speed := fieldGeodesicVariationSpeed
    (I := I) (M := M) curve field parameter
  have hspeedContinuous : Continuous speed :=
    fieldGeodesicVariationSpeed_continuous
      (I := I) (M := M) curve field hstate parameter
  have hdistanceLength : dist (curve first) (curve last) ≤
      ∫ time in first..last, speed time :=
    fieldGeodesicVariation_distance_le_integral_speed
      (I := I) (M := M) curve field hfirstLast
        hfieldFirst hfieldLast hstate parameter
  have hspeedSquareLower := continuous_speed_sq_integral_lower_bound
    speed hfirstLast hspeedContinuous hdistanceLength dist_nonneg
  rw [fieldGeodesicVariationEnergy_eq_integral_speed_sq
    (I := I) (M := M)]
  calc
    dist (curve first) (curve last) ^ 2 / (2 * (last - first)) =
        (2 : ℝ)⁻¹ *
          (dist (curve first) (curve last) ^ 2 / (last - first)) := by
            field_simp [ne_of_gt (sub_pos.mpr hfirstLast)]
    _ ≤ (2 : ℝ)⁻¹ * ∫ time in first..last, speed time ^ 2 :=
      mul_le_mul_of_nonneg_left hspeedSquareLower (by norm_num)

theorem fieldGeodesicVariationEnergyDensity_zero_eq
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ)
    (hstate : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)) time) :
    fieldGeodesicVariationEnergyDensity
        (I := I) (M := M) curve field 0 time =
      (2 : ℝ)⁻¹ * inner ℝ
        (curveVelocity (I := I) curve time)
        (curveVelocity (I := I) curve time) := by
  have hdensity := fieldGeodesicVariationEnergyDensity_eq_jacobiHalfNorm
    (I := I) (M := M) cov htor hmet curve field 0 time hstate
  rw [geodesic_initial] at hdensity
  simpa only [geodesicVariationJacobi_zero] using hdensity

theorem FieldGeodesicVariationDomination.eventually_energy_differentiableAt
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (first last : ℝ)
    (hdomination : FieldGeodesicVariationDomination
      (I := I) (M := M) cov htor curve field first last) :
    ∀ᶠ parameter in 𝓝 (0 : ℝ), DifferentiableAt ℝ
      (fieldGeodesicVariationEnergy
        (I := I) (M := M) curve field first last) parameter := by
  filter_upwards
      [hdomination.neighborhood_open.mem_nhds hdomination.zero_mem]
      with parameter hparameter
  have hderivative := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (hdomination.neighborhood_open.mem_nhds hparameter)
    (by
      filter_upwards
          [hdomination.neighborhood_open.mem_nhds hparameter]
          with current hcurrent
      exact hdomination.density_measurable current hcurrent)
    (hdomination.density_integrable parameter hparameter)
    (hdomination.first_measurable parameter hparameter)
    hdomination.density_lipschitz hdomination.firstBound_integrable
    (hdomination.density_hasDerivAt parameter hparameter)
  exact hderivative.2.differentiableAt

theorem fieldGeodesicVariationEnergy_isLocalMin_of_endpointDistance
    [MetricSpace M] [IsRiemannianManifold I M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (velocity : TangentSpace I p) {last : ℝ}
    (hvelocity : ‖velocity‖ = 1)
    (hminimizes :
      dist p (geodesic (I := I) (M := M) p velocity last) = last)
    (field : FieldAlong (I := I)
      (geodesic (I := I) (M := M) p velocity))
    (hfieldFirst : field 0 = 0) (hfieldLast : field last = 0)
    (hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current =>
        (⟨geodesic (I := I) (M := M) p velocity current,
          field current⟩ : TangentBundle I M)))
    (hlast : 0 < last) :
    IsLocalMin
      (fieldGeodesicVariationEnergy (I := I) (M := M)
        (geodesic (I := I) (M := M) p velocity) field 0 last) 0 := by
  let curve := geodesic (I := I) (M := M) p velocity
  let energy := fieldGeodesicVariationEnergy
    (I := I) (M := M) curve field 0 last
  have hendpointDistance : dist (curve 0) (curve last) = last := by
    simpa only [curve, geodesic_initial] using hminimizes
  have hcentralEnergy : energy 0 = last / 2 := by
    unfold energy fieldGeodesicVariationEnergy
    have hdensity : ∀ time,
        fieldGeodesicVariationEnergyDensity
            (I := I) (M := M) curve field 0 time = (2 : ℝ)⁻¹ := by
      intro time
      rw [fieldGeodesicVariationEnergyDensity_zero_eq
        (I := I) (M := M) cov htor hmet curve field time (hstate time),
        real_inner_self_eq_norm_sq]
      dsimp only [curve]
      rw [geodesic_curveVelocity_norm_eq_initial
        (I := I) (M := M) p velocity time, hvelocity]
      norm_num
    calc
      (∫ time in (0 : ℝ)..last,
          fieldGeodesicVariationEnergyDensity
            (I := I) (M := M) curve field 0 time) =
          ∫ _time in (0 : ℝ)..last, (2 : ℝ)⁻¹ := by
            apply intervalIntegral.integral_congr
            intro time _
            exact hdensity time
      _ = last / 2 := by simp; ring
  have hlower : ∀ parameter, last / 2 ≤ energy parameter := by
    intro parameter
    have hbound := fieldGeodesicVariationEnergy_lower_bound
      (I := I) (M := M) curve field hlast hfieldFirst hfieldLast
        hstate parameter
    rw [hendpointDistance] at hbound
    dsimp only [energy]
    calc
      last / 2 = last ^ 2 / (2 * (last - 0)) := by
        field_simp [ne_of_gt hlast]
        ring
      _ ≤ fieldGeodesicVariationEnergy
          (I := I) (M := M) curve field 0 last parameter := hbound
  change ∀ᶠ parameter in 𝓝 0, energy 0 ≤ energy parameter
  exact Filter.Eventually.of_forall fun parameter => by
    rw [hcentralEnergy]
    exact hlower parameter

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem parallelFieldCoordinate_contDiffAt_two
    (p : M) (curve : ℝ → M) (field : FieldAlong (I := I) curve) (time : ℝ)
    (hcurve : Continuous curve)
    (hsource : curve time ∈ (extChartAt I p).source)
    (hposition : ContDiffAt ℝ 2 (curveCoordinate (I := I) p curve) time)
    (hparallel : IsParallelAlong (I := I) (M := M) curve field) :
    ContDiffAt ℝ 2 (fieldAlongCoordinate (I := I) p curve field) time := by
  let position := curveCoordinate (I := I) p curve
  let velocity := deriv position
  let fieldCoordinate := fieldAlongCoordinate (I := I) p curve field
  let rightHandSide : ℝ → E := fun current =>
    -Submission.GeodesicODE.christoffel I M p
      (position current) (velocity current) (fieldCoordinate current)
  let derivative : ℝ → ℝ →L[ℝ] E := fun current =>
    ContinuousLinearMap.toSpanSingleton ℝ (rightHandSide current)
  have hparallelNear : ∀ᶠ current in 𝓝 time,
      IsParallelAt (I := I) (M := M) curve field current :=
    Filter.Eventually.of_forall fun current => hparallel current (Set.mem_univ current)
  have hfieldCoordinate : ContDiffAt ℝ 1 fieldCoordinate time :=
    locallyParallelFieldAlong_coordinate_contDiffAt
      (I := I) (M := M) p curve field time hcurve hposition hsource hparallelNear
  have hvelocity : ContDiffAt ℝ 1 velocity time := by
    exact hposition.derivWithin (m := 1) (by norm_num)
  have hpositionTarget : position time ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hsource
  have hchristoffel : ContDiffAt ℝ 1
      (Submission.GeodesicODE.christoffel I M p) (position time) :=
    ((Submission.GeodesicODE.christoffel_contDiffOn I M p)
      (position time) hpositionTarget).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hpositionTarget)
  have hcoefficient := (hchristoffel.comp time (hposition.of_le (by norm_num))).clm_apply
    hvelocity
  have hrightHandSide : ContDiffAt ℝ 1 rightHandSide time :=
    (hcoefficient.clm_apply hfieldCoordinate).neg
  have hderivative : ContDiffAt ℝ 1 derivative time :=
    (ContinuousLinearMap.toSpanSingletonCLE
      (𝕜 := ℝ) (E := E)).contDiff.contDiffAt.comp time hrightHandSide
  have hsourceNear : ∀ᶠ current in 𝓝 time,
      curve current ∈ (extChartAt I p).source :=
    hcurve.continuousAt ((isOpen_extChartAt_source p).mem_nhds hsource)
  have hpositionNear : ∀ᶠ current in 𝓝 time,
      ContDiffAt ℝ 2 position current := hposition.eventually (by norm_num)
  let domain : Set ℝ := {current |
    curve current ∈ (extChartAt I p).source ∧ ContDiffAt ℝ 2 position current}
  have hdomain : domain ∈ 𝓝 time := hsourceNear.and hpositionNear
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  refine ⟨derivative, ⟨domain, hdomain, ?_⟩, hderivative⟩
  intro current hcurrent
  have hcurrentDerivative := isParallelAt_hasDerivAt_fieldAlongCoordinate
    (I := I) (M := M) p curve field current hcurve hcurrent.1
      (hcurrent.2.differentiableAt (by norm_num))
      (hparallel current (Set.mem_univ current))
  simpa only [derivative, rightHandSide, position, velocity, fieldCoordinate] using
    hcurrentDerivative.hasFDerivAt

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem parallelFieldTangentState_contMDiff_two
    (curve : ℝ → M) (field : FieldAlong (I := I) curve)
    (hcurveSmooth : ContMDiff 𝓘(ℝ, ℝ) I 2 curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hparallel : IsParallelAlong (I := I) (M := M) curve field) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun time => (⟨curve time, field time⟩ : TangentBundle I M)) := by
  intro time
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hcurveSmooth time, ?_⟩
  have hcoordinate := parallelFieldCoordinate_contDiffAt_two
    (I := I) (M := M) (curve time) curve field time hcurve
      (mem_extChartAt_source (curve time)) (hposition time) hparallel
  unfold fieldAlongCoordinate at hcoordinate
  exact hcoordinate.contMDiffAt

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem fiberScale_joint_contMDiff_two :
    ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) I.tangent 2
      (fun data : ℝ × TangentBundle I M =>
        Submission.GeodesicFlow.fiberScale I data.1 data.2) := by
  intro data
  let trivialization :=
    FiberBundle.trivializationAt E (fun x : M => TangentSpace I x) data.2.1
  have hstate : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) I.tangent 2
      (fun input : ℝ × TangentBundle I M => input.2) data := contMDiffAt_snd
  rw [Bundle.contMDiffAt_totalSpace] at hstate ⊢
  refine ⟨hstate.1, ?_⟩
  apply (contMDiffAt_fst.smul hstate.2).congr_of_eventuallyEq
  filter_upwards [((FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp
    continuousAt_snd).preimage_mem_nhds
      (trivialization.open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt
          E (fun x : M => TangentSpace I x) data.2.1))] with input hinput
  change input.2.1 ∈ trivialization.baseSet at hinput
  change (trivialization
      (Submission.GeodesicFlow.fiberScale I input.1 input.2)).2 =
    input.1 • (trivialization input.2).2
  exact (trivialization.linear ℝ hinput).map_smul input.1 input.2.2

theorem bonnetSineScalar_contDiff_two
    {source last : ℝ} (hsourceLast : source < last) :
    ContDiff ℝ 2 (bonnetSineScalar source last) := by
  have heq : bonnetSineScalar source last = fun time =>
      Real.sin (Real.sqrt (bonnetSineCurvature source last) * (time - source)) *
        (Real.sqrt (bonnetSineCurvature source last))⁻¹ := by
    funext time
    rw [bonnetSineScalar, sn_of_pos (bonnetSineCurvature_pos hsourceLast)]
  rw [heq]
  exact (Real.contDiff_sin.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul contDiff_const

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
theorem bonnetSineFieldTangentState_contMDiff_two
    (curve : ℝ → M) (parallel : FieldAlong (I := I) curve)
    {source last : ℝ} (hsourceLast : source < last)
    (hcurveSmooth : ContMDiff 𝓘(ℝ, ℝ) I 2 curve)
    (hcurve : Continuous curve)
    (hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time)
    (hparallel : IsParallelAlong (I := I) (M := M) curve parallel) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun time => (⟨curve time,
        bonnetSineField (I := I) source last curve parallel time⟩ :
          TangentBundle I M)) := by
  let parallelState : ℝ → TangentBundle I M := fun time => ⟨curve time, parallel time⟩
  let input : ℝ → ℝ × TangentBundle I M := fun time =>
    (bonnetSineScalar source last time, parallelState time)
  have hparallelState : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2 parallelState :=
    parallelFieldTangentState_contMDiff_two
      (I := I) (M := M) curve parallel hcurveSmooth hcurve hposition hparallel
  have hinput : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I.tangent) 2 input :=
    (bonnetSineScalar_contDiff_two hsourceLast).contMDiff.prodMk hparallelState
  have hscaled := (fiberScale_joint_contMDiff_two
    (I := I) (M := M)).comp hinput
  change ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
    (fun time => Submission.GeodesicFlow.fiberScale I
      (bonnetSineScalar source last time)
      (⟨curve time, parallel time⟩ : TangentBundle I M)) at hscaled
  simpa only [input, parallelState, Submission.GeodesicFlow.fiberScale,
    bonnetSineField] using hscaled

set_option maxHeartbeats 3000000 in
theorem expMapTangentMap_radial_of_ne_zero
    [RegularSpace M] [SigmaCompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (direction : TangentSpace I p) {radius : ℝ} (hradius : radius ≠ 0) :
    expMapTangentMap (I := I) (M := M) p (radius • direction) direction =
      curveVelocity (I := I)
        (geodesic (I := I) (M := M) p direction) radius := by
  let curve := geodesic (I := I) (M := M) p direction
  let velocity := curveVelocity (I := I) curve
  let radial : FieldAlong (I := I) curve := fun time => time • velocity time
  let jacobi := geodesicVelocityVariation
    (I := I) (M := M) p direction direction
  have hgeodesic : IsGlobalGeodesic (I := I) (M := M) curve :=
    ⟨p, direction, rfl⟩
  have hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) p direction
  have hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time :=
    geodesic_curveCoordinate_contDiffAt_two (I := I) (M := M) p direction
  have hparallel : IsParallelAlong (I := I) (M := M) curve velocity :=
    geodesic_curveVelocity_isParallelAlong (I := I) (M := M) p direction
  have hcovRadial (time : ℝ) :
      covariantDerivativeAlong (I := I) (M := M) curve radial time =
        velocity time := by
    have hcurveDifferentiable := (hparallel time (Set.mem_univ time)).1
    have hvelocityDifferentiable := (hparallel time (Set.mem_univ time)).2.1
    have hcoordinate := (fieldAlongDifferentiableAt_iff_inChart
      (I := I) (curve time) curve velocity time hcurve
        (mem_extChartAt_source (curve time)) hcurveDifferentiable).mp
          hvelocityDifferentiable
    have hformula := covariantDerivativeAlong_smul
      (I := I) (M := M) curve velocity id time hcurve.continuousAt
        hcoordinate differentiableAt_id
    simpa only [radial, id_eq, (hparallel time (Set.mem_univ time)).2.2,
      deriv_id, one_smul, smul_zero, add_zero] using hformula
  have hcovRadialFunction :
      (fun time => covariantDerivativeAlong
        (I := I) (M := M) curve radial time) = velocity := by
    funext time
    exact hcovRadial time
  have hradialJacobi : IsJacobiField
      (I := I) (M := M) cov htor curve radial := by
    refine ⟨hgeodesic, fun time _ => ?_⟩
    have hcurveDifferentiable := (hparallel time (Set.mem_univ time)).1
    have hvelocityDifferentiable := (hparallel time (Set.mem_univ time)).2.1
    have hradialDifferentiable : FieldAlongDifferentiableAt
        (I := I) curve radial time := by
      exact fieldAlongDifferentiableAt_smul
        (I := I) curve velocity id time hcurve hcurveDifferentiable
          hvelocityDifferentiable differentiableAt_id
    have hradialDerivativeDifferentiable : FieldAlongDifferentiableAt
        (I := I) curve
        (fun current => covariantDerivativeAlong
          (I := I) (M := M) curve radial current) time := by
      rw [hcovRadialFunction]
      exact hvelocityDifferentiable
    refine ⟨⟨hradialDifferentiable, hradialDerivativeDifferentiable⟩, ?_⟩
    rw [hcovRadialFunction, (hparallel time (Set.mem_univ time)).2.2]
    have hcurvatureSelf : curvatureAt (I := I) cov htor (curve time)
        (velocity time) (velocity time) (velocity time) = 0 := by
      let value := curvatureAt (I := I) cov htor (curve time)
        (velocity time) (velocity time) (velocity time)
      have hswap : value = -value := curvatureAt_swap
        (I := I) cov htor (curve time) (velocity time) (velocity time)
          (velocity time)
      have hsum : value + value = 0 := by
        calc
          value + value = -value + value :=
            congrArg (fun current => current + value) hswap
          _ = 0 := neg_add_cancel value
      have htwo : (2 : ℝ) • value = 0 := by
        simpa only [two_smul] using hsum
      exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
    change curvatureAtValue (I := I) cov (curve time)
      (velocity time) (velocity time) (velocity time) = 0 at hcurvatureSelf
    change 0 + curvatureAtValue (I := I) cov (curve time)
      (radial time) (curveVelocity (I := I) curve time)
        (curveVelocity (I := I) curve time) = 0
    dsimp only [radial, velocity]
    rw [curvatureAtValue_smul_first, hcurvatureSelf, smul_zero, add_zero]
  have hjacobi : IsJacobiField (I := I) (M := M) cov htor curve jacobi :=
    geodesicVelocityVariation_isJacobiField
      (I := I) (M := M) cov htor hmet p direction direction
  have hradialZero : radial 0 = 0 := by
    simp only [radial, zero_smul]
  have hjacobiZero : jacobi 0 = 0 :=
    geodesicVelocityVariation_zero
      (I := I) (M := M) p direction direction
  have hvelocityZero : velocity 0 = direction := by
    have hstate := globalGeodesicOrbit_snd_eq_curveVelocity
      (I := I) (M := M) (⟨p, direction⟩ : TangentBundle I M) 0
    rw [globalGeodesicOrbit_initial] at hstate
    exact hstate.symm
  have hjacobiDerivativeZero : covariantDerivativeAlong
      (I := I) (M := M) curve jacobi 0 = direction :=
    geodesicVelocityVariation_covariantDerivative_zero
      (I := I) (M := M) cov htor hmet p direction direction
  have hradialDerivativeZero : covariantDerivativeAlong
      (I := I) (M := M) curve radial 0 = direction := by
    rw [hcovRadial, hvelocityZero]
  have hfields : jacobi = radial :=
    jacobiField_unique (I := I) (M := M) cov htor hmet curve 0 hcurve hposition
      jacobi radial hjacobi hradialJacobi (hjacobiZero.trans hradialZero.symm)
        (hjacobiDerivativeZero.trans hradialDerivativeZero.symm)
  have hrelation := geodesicTimeTangentMap_eq_expMapTangentMap_smul
    (I := I) (M := M) p direction direction radius
  change jacobi radius =
    expMapTangentMap (I := I) (M := M) p (radius • direction)
      (radius • direction) at hrelation
  rw [hfields] at hrelation
  change radius • velocity radius = _ at hrelation
  rw [map_smul] at hrelation
  exact (smul_right_injective (TangentSpace I
    (expMap (I := I) (M := M) p (radius • direction))) hradius)
      hrelation.symm


set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem expMapTangentMap_polar_norm_le_model
    [RegularSpace M] [SigmaCompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (tangent angularDirection : TangentSpace I p)
    (radialRate radius : ℝ)
    (htangentUnit : ‖tangent‖ = 1)
    (horthogonal : inner ℝ angularDirection tangent = 0)
    (hradiusPositive : 0 < radius)
    (hradius : radius < Real.pi / 2)
    (hwindow : radius < Real.pi /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor)) :
    ‖expMapTangentMap (I := I) (M := M) p (radius • tangent)
        (radialRate • tangent + radius • angularDirection)‖ ≤
      Real.sqrt (radialRate ^ 2 +
        (sn (pinchingConstant (I := I) hdim cov htor) radius *
          ‖angularDirection‖) ^ 2) := by
  rw [expMap_smul (I := I) (M := M) p tangent radius]
  let curvature := pinchingConstant (I := I) hdim cov htor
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
            expMapTangentMap (I := I) (M := M) p (radius • tangent) tangent +
          expMapTangentMap (I := I) (M := M) p (radius • tangent)
            (radius • angularDirection) := by rw [map_smul]
      _ = radialRate • radialVelocity + angularVelocity := by
        rw [expMapTangentMap_radial_of_ne_zero
          (I := I) (M := M) cov htor hmet p tangent hradiusPositive.ne',
          ← geodesicTimeTangentMap_eq_expMapTangentMap_smul]
  have hangularNorm : ‖angularVelocity‖ ≤ sn curvature radius *
      ‖angularDirection‖ := by
    exact localWeakRadialGeodesicTangent_le_model
      (I := I) (M := M) hdim cov htor hmet hpinch p tangent angularDirection
        htangentUnit horthogonal hradiusPositive.le hradius hwindow
  have hradialNorm : ‖radialVelocity‖ = 1 := by
    exact (geodesic_curveVelocity_norm_eq_initial
      (I := I) (M := M) p tangent radius).trans htangentUnit
  have hangularOrthogonal : inner ℝ angularVelocity radialVelocity = 0 := by
    change inner ℝ
        (geodesicVelocityVariation
          (I := I) (M := M) p tangent angularDirection radius)
        (curveVelocity (I := I)
          (geodesic (I := I) (M := M) p tangent) radius) = 0
    rw [inner_geodesicVelocityVariation_curveVelocity
      (I := I) (M := M) cov htor hmet p tangent angularDirection radius
        hradiusPositive.le,
      horthogonal, mul_zero]
  have hradialAngularOrthogonal : inner ℝ radialVelocity angularVelocity = 0 := by
    rw [real_inner_comm, hangularOrthogonal]
  have hnormSq : ‖radialRate • radialVelocity + angularVelocity‖ ^ 2 =
      radialRate ^ 2 + ‖angularVelocity‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, hradialAngularOrthogonal,
      mul_zero, mul_zero, norm_smul, hradialNorm, mul_one, Real.norm_eq_abs,
      sq_abs, add_zero]
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hmodelNonnegative : 0 ≤ sn curvature radius * ‖angularDirection‖ :=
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
    congrArg (fun value =>
      (@norm _ geodesicNorm value) ^ 2) hdecompose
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
theorem expMapTangentMap_polar_norm_lt_unitModel
    [RegularSpace M] [SigmaCompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (tangent angularDirection : TangentSpace I p)
    (radialRate radius : ℝ)
    (htangentUnit : ‖tangent‖ = 1)
    (horthogonal : inner ℝ angularDirection tangent = 0)
    (hangularDirection : angularDirection ≠ 0)
    (hradiusPositive : 0 < radius)
    (hradius : radius < Real.pi / 2)
    (hwindow : radius < Real.pi /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor)) :
    ‖expMapTangentMap (I := I) (M := M) p (radius • tangent)
        (radialRate • tangent + radius • angularDirection)‖ <
      Real.sqrt (radialRate ^ 2 +
        (sn 1 radius * ‖angularDirection‖) ^ 2) := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  have hcurvature : 1 < curvature := by
    exact one_lt_pinchingConstant (I := I) hdim cov htor hpinch
  have hsnStrict : sn curvature radius < sn 1 radius :=
    sn_lt_sn_one_of_one_lt_curvature hcurvature hradiusPositive hwindow
  have hangularNorm : 0 < ‖angularDirection‖ := norm_pos_iff.mpr hangularDirection
  have hscaledStrict :
      sn curvature radius * ‖angularDirection‖ <
        sn 1 radius * ‖angularDirection‖ :=
    mul_lt_mul_of_pos_right hsnStrict hangularNorm
  have hcurvatureScaledNonnegative :
      0 ≤ sn curvature radius * ‖angularDirection‖ := by
    exact mul_nonneg
      (sn_pos (zero_lt_one.trans hcurvature) hradiusPositive hwindow).le
      (norm_nonneg _)
  have honeScaledNonnegative :
      0 ≤ sn 1 radius * ‖angularDirection‖ :=
    hcurvatureScaledNonnegative.trans hscaledStrict.le
  have hsquareStrict :
      (sn curvature radius * ‖angularDirection‖) ^ 2 <
        (sn 1 radius * ‖angularDirection‖) ^ 2 :=
    (sq_lt_sq₀ hcurvatureScaledNonnegative honeScaledNonnegative).2 hscaledStrict
  have hsqrtStrict :
      Real.sqrt (radialRate ^ 2 +
          (sn curvature radius * ‖angularDirection‖) ^ 2) <
        Real.sqrt (radialRate ^ 2 +
          (sn 1 radius * ‖angularDirection‖) ^ 2) := by
    have hinsides :
        radialRate ^ 2 +
            (sn curvature radius * ‖angularDirection‖) ^ 2 <
          radialRate ^ 2 +
            (sn 1 radius * ‖angularDirection‖) ^ 2 := by
      linarith
    exact Real.sqrt_lt_sqrt
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) hinsides
  exact (expMapTangentMap_polar_norm_le_model hdim cov htor hmet hpinch p
    tangent angularDirection radialRate radius htangentUnit horthogonal
      hradiusPositive hradius hwindow).trans_lt hsqrtStrict


set_option maxHeartbeats 4000000 in
theorem mfderiv_expMap_polarPath_norm_le_model
    [RegularSpace M] [SigmaCompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (radiusPath : ℝ → ℝ)
    (directionPath : ℝ → TangentSpace I p)
    (parameter radialRate : ℝ) (angularDirection : TangentSpace I p)
    (hradiusDerivative : HasDerivAt radiusPath radialRate parameter)
    (hdirectionDerivative : HasDerivAt directionPath angularDirection parameter)
    (hdirectionUnit : ‖directionPath parameter‖ = 1)
    (horthogonal : inner ℝ angularDirection (directionPath parameter) = 0)
    (hradiusPositive : 0 < radiusPath parameter)
    (hradius : radiusPath parameter < Real.pi / 2)
    (hwindow : radiusPath parameter < Real.pi /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor)) :
    ‖mfderiv 𝓘(ℝ, ℝ) I
        (fun current => expMap (I := I) (M := M) p
          (radiusPath current • directionPath current)) parameter 1‖ ≤
      Real.sqrt (radialRate ^ 2 +
        (sn (pinchingConstant (I := I) hdim cov htor)
          (radiusPath parameter) * ‖angularDirection‖) ^ 2) := by
  let tangentPath : ℝ → TangentSpace I p :=
    fun current => radiusPath current • directionPath current
  have htangentDerivative : HasDerivAt tangentPath
      (radiusPath parameter • angularDirection +
        radialRate • directionPath parameter) parameter := by
    exact hradiusDerivative.smul hdirectionDerivative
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
  exact expMapTangentMap_polar_norm_le_model
    (I := I) (M := M) hdim cov htor hmet hpinch p
      (directionPath parameter) angularDirection radialRate (radiusPath parameter)
      hdirectionUnit horthogonal hradiusPositive hradius hwindow

set_option maxHeartbeats 4000000 in
theorem mfderiv_expMap_polarPath_norm_lt_unitModel
    [RegularSpace M] [SigmaCompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (radiusPath : ℝ → ℝ)
    (directionPath : ℝ → TangentSpace I p)
    (parameter radialRate : ℝ) (angularDirection : TangentSpace I p)
    (hradiusDerivative : HasDerivAt radiusPath radialRate parameter)
    (hdirectionDerivative : HasDerivAt directionPath angularDirection parameter)
    (hdirectionUnit : ‖directionPath parameter‖ = 1)
    (horthogonal : inner ℝ angularDirection (directionPath parameter) = 0)
    (hangularDirection : angularDirection ≠ 0)
    (hradiusPositive : 0 < radiusPath parameter)
    (hradius : radiusPath parameter < Real.pi / 2)
    (hwindow : radiusPath parameter < Real.pi /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor)) :
    ‖mfderiv 𝓘(ℝ, ℝ) I
        (fun current => expMap (I := I) (M := M) p
          (radiusPath current • directionPath current)) parameter 1‖ <
      Real.sqrt (radialRate ^ 2 +
        (sn 1 (radiusPath parameter) * ‖angularDirection‖) ^ 2) := by
  let tangentPath : ℝ → TangentSpace I p :=
    fun current => radiusPath current • directionPath current
  have htangentDerivative : HasDerivAt tangentPath
      (radiusPath parameter • angularDirection +
        radialRate • directionPath parameter) parameter := by
    exact hradiusDerivative.smul hdirectionDerivative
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
        radialRate • directionPath parameter)‖ < _
  rw [add_comm]
  exact expMapTangentMap_polar_norm_lt_unitModel hdim cov htor hmet hpinch p
    (directionPath parameter) angularDirection radialRate (radiusPath parameter)
      hdirectionUnit horthogonal hangularDirection hradiusPositive hradius hwindow


set_option maxHeartbeats 4000000 in
theorem riemannianEDist_expMap_polarPath_le_modelLength
    [RegularSpace M] [SigmaCompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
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
      radiusPath parameter < Real.pi /
        Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hmodelLength :
      ∫⁻ parameter in Icc firstParameter lastParameter,
          ENNReal.ofReal (Real.sqrt ((radialRate parameter) ^ 2 +
            (sn (pinchingConstant (I := I) hdim cov htor)
              (radiusPath parameter) * ‖angularDirection parameter‖) ^ 2)) ≤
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
    (mfderiv_expMap_polarPath_norm_le_model
      (I := I) (M := M) hdim cov htor hmet hpinch p radiusPath directionPath
        parameter (radialRate parameter) (angularDirection parameter)
        (hradiusDerivative parameter hparameter)
        (hdirectionDerivative parameter hparameter)
        (hdirectionUnit parameter hparameter)
        (horthogonal parameter hparameter)
        (hradiusPositive parameter hparameter)
        (hradius parameter hparameter) (hwindow parameter hparameter))


set_option maxHeartbeats 4000000 in
theorem riemannianEDist_expMap_polarPath_lt_unitModelLength
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [RegularSpace M] [SigmaCompactSpace M]
    [Nonempty M] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (radiusPath radialRate : ℝ → ℝ)
    (directionPath angularDirection : ℝ → TangentSpace I p)
    {firstParameter lastParameter : ℝ} (hparameters : firstParameter < lastParameter)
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
    (hangularDirection : ∀ parameter ∈ Icc firstParameter lastParameter,
      angularDirection parameter ≠ 0)
    (hradiusPositive : ∀ parameter ∈ Icc firstParameter lastParameter,
      0 < radiusPath parameter)
    (hradius : ∀ parameter ∈ Icc firstParameter lastParameter,
      radiusPath parameter < Real.pi / 2)
    (hwindow : ∀ parameter ∈ Icc firstParameter lastParameter,
      radiusPath parameter < Real.pi /
        Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hmodelMeasurable : Measurable (fun parameter =>
      ENNReal.ofReal (Real.sqrt ((radialRate parameter) ^ 2 +
        (sn 1 (radiusPath parameter) * ‖angularDirection parameter‖) ^ 2))))
    (hmodelFinite :
      (∫⁻ parameter in Icc firstParameter lastParameter,
          ENNReal.ofReal (Real.sqrt ((radialRate parameter) ^ 2 +
            (sn 1 (radiusPath parameter) * ‖angularDirection parameter‖) ^ 2))) ≠
        (⊤ : ENNReal)) :
    Manifold.riemannianEDist I
        (expMap (I := I) (M := M) p
          (radiusPath firstParameter • directionPath firstParameter))
        (expMap (I := I) (M := M) p
          (radiusPath lastParameter • directionPath lastParameter)) <
      ∫⁻ parameter in Icc firstParameter lastParameter,
          ENNReal.ofReal (Real.sqrt ((radialRate parameter) ^ 2 +
            (sn 1 (radiusPath parameter) * ‖angularDirection parameter‖) ^ 2)) := by
  let liftedPath : ℝ → M := fun current =>
    expMap (I := I) (M := M) p
      (radiusPath current • directionPath current)
  let actualSpeed : ℝ → ENNReal := fun parameter =>
    ‖mfderiv 𝓘(ℝ, ℝ) I liftedPath parameter 1‖ₑ
  let modelSpeed : ℝ → ENNReal := fun parameter =>
    ENNReal.ofReal (Real.sqrt ((radialRate parameter) ^ 2 +
      (sn 1 (radiusPath parameter) * ‖angularDirection parameter‖) ^ 2))
  have hspeed : ∀ parameter ∈ Icc firstParameter lastParameter,
      actualSpeed parameter < modelSpeed parameter := by
    intro parameter hparameter
    have hreal := mfderiv_expMap_polarPath_norm_lt_unitModel
      hdim cov htor hmet hpinch p radiusPath directionPath parameter
        (radialRate parameter) (angularDirection parameter)
        (hradiusDerivative parameter hparameter)
        (hdirectionDerivative parameter hparameter)
        (hdirectionUnit parameter hparameter)
        (horthogonal parameter hparameter)
        (hangularDirection parameter hparameter)
        (hradiusPositive parameter hparameter)
        (hradius parameter hparameter) (hwindow parameter hparameter)
    have hmodelPositive : 0 < Real.sqrt ((radialRate parameter) ^ 2 +
        (sn 1 (radiusPath parameter) * ‖angularDirection parameter‖) ^ 2) :=
      (norm_nonneg _).trans_lt hreal
    dsimp only [actualSpeed, modelSpeed, liftedPath]
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hmodelPositive).2 hreal
  have hactualLe :
      (∫⁻ parameter in Icc firstParameter lastParameter, actualSpeed parameter) ≤
        ∫⁻ parameter in Icc firstParameter lastParameter, modelSpeed parameter := by
    apply setLIntegral_mono' measurableSet_Icc
    intro parameter hparameter
    exact (hspeed parameter hparameter).le
  have hactualFinite :
      (∫⁻ parameter in Icc firstParameter lastParameter, actualSpeed parameter) ≠
        (⊤ : ENNReal) := ne_top_of_le_ne_top hmodelFinite hactualLe
  have hintervalMeasure : volume (Icc firstParameter lastParameter) ≠ 0 := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hparameters)
  have hlengthStrict :
      (∫⁻ parameter in Icc firstParameter lastParameter, actualSpeed parameter) <
        ∫⁻ parameter in Icc firstParameter lastParameter, modelSpeed parameter := by
    apply MeasureTheory.setLIntegral_strict_mono measurableSet_Icc
      hintervalMeasure
    · exact hmodelMeasurable
    · exact hactualFinite
    · exact Filter.Eventually.of_forall fun parameter hparameter =>
        hspeed parameter hparameter
  have hdistance : Manifold.riemannianEDist I
      (liftedPath firstParameter) (liftedPath lastParameter) ≤
      Manifold.pathELength I liftedPath firstParameter lastParameter :=
    Manifold.riemannianEDist_le_pathELength
      hliftSmooth rfl rfl hparameters.le
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc] at hdistance
  exact hdistance.trans_lt hlengthStrict


noncomputable abbrev ModelPolarAmbient (V : Type*) := WithLp 2 (ℝ × V)

noncomputable def modelPolarPoint
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature radius : ℝ) (direction : V) : ModelPolarAmbient V :=
  WithLp.toLp 2
    (Real.cos (Real.sqrt curvature * radius),
      Real.sin (Real.sqrt curvature * radius) • direction)

@[simp] theorem modelPolarPoint_fst
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature radius : ℝ) (direction : V) :
    (modelPolarPoint curvature radius direction).fst =
      Real.cos (Real.sqrt curvature * radius) := rfl

@[simp] theorem modelPolarPoint_snd
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature radius : ℝ) (direction : V) :
    (modelPolarPoint curvature radius direction).snd =
      Real.sin (Real.sqrt curvature * radius) • direction := rfl

@[simp] theorem modelPolarPoint_inner
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature firstRadius lastRadius : ℝ) (first last : V) :
    inner ℝ (modelPolarPoint curvature firstRadius first)
        (modelPolarPoint curvature lastRadius last) =
      Real.cos (Real.sqrt curvature * firstRadius) *
          Real.cos (Real.sqrt curvature * lastRadius) +
        Real.sin (Real.sqrt curvature * firstRadius) *
          Real.sin (Real.sqrt curvature * lastRadius) * inner ℝ first last := by
  simp only [WithLp.prod_inner_apply, modelPolarPoint,
    RCLike.inner_apply, conj_trivial, real_inner_smul_left,
    real_inner_smul_right]
  ring

@[simp] theorem modelPolarPoint_norm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature radius : ℝ) (direction : V) (hdirection : ‖direction‖ = 1) :
    ‖modelPolarPoint curvature radius direction‖ = 1 := by
  have hinner := modelPolarPoint_inner curvature radius radius direction direction
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hdirection] at hinner
  have htrig := Real.sin_sq_add_cos_sq (Real.sqrt curvature * radius)
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  nlinarith

noncomputable def modelPolarVelocity
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature radius : ℝ) (direction : V)
    (radialRate : ℝ) (angularDirection : V) : ModelPolarAmbient V :=
  WithLp.toLp 2
    (-Real.sqrt curvature * Real.sin (Real.sqrt curvature * radius) * radialRate,
      (Real.sqrt curvature * Real.cos (Real.sqrt curvature * radius) * radialRate) •
          direction +
        Real.sin (Real.sqrt curvature * radius) • angularDirection)

@[simp] theorem modelPolarVelocity_fst
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature radius : ℝ) (direction : V)
    (radialRate : ℝ) (angularDirection : V) :
    (modelPolarVelocity curvature radius direction radialRate angularDirection).fst =
      -Real.sqrt curvature * Real.sin (Real.sqrt curvature * radius) *
        radialRate := rfl

@[simp] theorem modelPolarVelocity_snd
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature radius : ℝ) (direction : V)
    (radialRate : ℝ) (angularDirection : V) :
    (modelPolarVelocity curvature radius direction radialRate angularDirection).snd =
      (Real.sqrt curvature * Real.cos (Real.sqrt curvature * radius) * radialRate) •
          direction +
        Real.sin (Real.sqrt curvature * radius) • angularDirection := rfl

theorem modelPolarVelocity_norm_sq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (radius : ℝ) (direction : V) (radialRate : ℝ) (angularDirection : V)
    (hdirection : ‖direction‖ = 1)
    (horthogonal : inner ℝ angularDirection direction = 0) :
    ‖modelPolarVelocity curvature radius direction radialRate angularDirection‖ ^ 2 =
      curvature * radialRate ^ 2 +
        Real.sin (Real.sqrt curvature * radius) ^ 2 * ‖angularDirection‖ ^ 2 := by
  let angle := Real.sqrt curvature * radius
  have hsqrt : Real.sqrt curvature ^ 2 = curvature :=
    Real.sq_sqrt hcurvature.le
  have hreverse : inner ℝ direction angularDirection = 0 := by
    rw [real_inner_comm, horthogonal]
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change
    ‖-Real.sqrt curvature * Real.sin angle * radialRate‖ ^ 2 +
        ‖(Real.sqrt curvature * Real.cos angle * radialRate) • direction +
          Real.sin angle • angularDirection‖ ^ 2 = _
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    hreverse, mul_zero, mul_zero, norm_smul, norm_smul, hdirection,
    mul_one, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [mul_zero, add_zero, mul_pow, sq_abs]
  dsimp only [angle]
  ring_nf
  rw [hsqrt]
  have hscaled : curvature * radialRate ^ 2 *
      (Real.sin (Real.sqrt curvature * radius) ^ 2 +
        Real.cos (Real.sqrt curvature * radius) ^ 2) =
      curvature * radialRate ^ 2 := by
    rw [Real.sin_sq_add_cos_sq, mul_one]
  nlinarith [hscaled]

theorem modelPolarVelocity_scaled_norm_sq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (radius : ℝ) (direction : V) (radialRate : ℝ) (angularDirection : V)
    (hdirection : ‖direction‖ = 1)
    (horthogonal : inner ℝ angularDirection direction = 0) :
    ‖modelPolarVelocity curvature radius direction radialRate angularDirection‖ ^ 2 /
        curvature =
      radialRate ^ 2 + (sn curvature radius * ‖angularDirection‖) ^ 2 := by
  rw [modelPolarVelocity_norm_sq hcurvature radius direction radialRate
    angularDirection hdirection horthogonal]
  rw [sn, if_pos hcurvature]
  have hsqrtPositive : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hsqrtSq : Real.sqrt curvature ^ 2 = curvature :=
    Real.sq_sqrt hcurvature.le
  field_simp [ne_of_gt hcurvature, ne_of_gt hsqrtPositive]
  ring_nf
  rw [hsqrtSq]

theorem hasDerivAt_modelPolarPoint
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature : ℝ) (radiusPath : ℝ → ℝ) (directionPath : ℝ → V)
    (parameter radialRate : ℝ) (angularDirection : V)
    (hradius : HasDerivAt radiusPath radialRate parameter)
    (hdirection : HasDerivAt directionPath angularDirection parameter) :
    HasDerivAt
      (fun current => modelPolarPoint curvature (radiusPath current)
        (directionPath current))
      (modelPolarVelocity curvature (radiusPath parameter)
        (directionPath parameter) radialRate angularDirection)
      parameter := by
  have hangle : HasDerivAt
      (fun current => Real.sqrt curvature * radiusPath current)
      (Real.sqrt curvature * radialRate) parameter :=
    hradius.const_mul (Real.sqrt curvature)
  have hfirst := hangle.cos
  have hsecond := hangle.sin.smul hdirection
  have hpair := hfirst.prodMk hsecond
  have hl2 :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V).symm.hasFDerivAt).comp parameter
      hpair.hasFDerivAt |>.hasDerivAt
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hl2
  have hsymm (value : ℝ × V) :
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V).symm value =
        WithLp.toLp 2 value := rfl
  change HasDerivAt
    (fun current => WithLp.toLp 2
      (Real.cos (Real.sqrt curvature * radiusPath current),
        Real.sin (Real.sqrt curvature * radiusPath current) • directionPath current))
    (WithLp.toLp 2
      (-Real.sin (Real.sqrt curvature * radiusPath parameter) *
          (Real.sqrt curvature * radialRate),
        Real.sin (Real.sqrt curvature * radiusPath parameter) •
            angularDirection +
          (Real.cos (Real.sqrt curvature * radiusPath parameter) *
            (Real.sqrt curvature * radialRate)) • directionPath parameter))
      parameter at hl2
  convert hl2 using 1 <;> simp only [modelPolarPoint, modelPolarVelocity]
  congr 2
  · ring
  · module


noncomputable def sphericalInterpolation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first last : V) (angle time : ℝ) : V :=
  (Real.sin (angle - time) / Real.sin angle) • first +
    (Real.sin time / Real.sin angle) • last

noncomputable def sphericalInterpolationVelocity
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first last : V) (angle time : ℝ) : V :=
  (-Real.cos (angle - time) / Real.sin angle) • first +
    (Real.cos time / Real.sin angle) • last

noncomputable def modelHingeAngle
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature firstRadius lastRadius : ℝ) (first last : V) : ℝ :=
  Real.arccos (inner ℝ (modelPolarPoint curvature firstRadius first)
    (modelPolarPoint curvature lastRadius last))

noncomputable def modelHingeDistance
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature firstRadius lastRadius : ℝ) (first last : V) : ℝ :=
  modelHingeAngle curvature firstRadius lastRadius first last /
    Real.sqrt curvature

noncomputable def modelSphereDistance
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature : ℝ) (first last : ModelPolarAmbient V) : ℝ :=
  Real.arccos (inner ℝ first last) / Real.sqrt curvature

theorem arccos_inner_eq_angle_of_norm_eq_one
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {first last : V} (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1) :
    Real.arccos (inner ℝ first last) =
      InnerProductGeometry.angle first last := by
  rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hfirst hlast,
    Real.arccos_cos (InnerProductGeometry.angle_nonneg first last)
      (InnerProductGeometry.angle_le_pi first last)]

theorem modelSphereDistance_eq_angle
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature : ℝ) {first last : ModelPolarAmbient V}
    (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1) :
    modelSphereDistance curvature first last =
      InnerProductGeometry.angle first last / Real.sqrt curvature := by
  rw [modelSphereDistance,
    arccos_inner_eq_angle_of_norm_eq_one hfirst hlast]

theorem modelSphereDistance_triangle
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (first middle last : ModelPolarAmbient V)
    (hfirst : ‖first‖ = 1) (hmiddle : ‖middle‖ = 1)
    (hlast : ‖last‖ = 1) :
    modelSphereDistance curvature first last ≤
      modelSphereDistance curvature first middle +
        modelSphereDistance curvature middle last := by
  rw [modelSphereDistance_eq_angle curvature hfirst hlast,
    modelSphereDistance_eq_angle curvature hfirst hmiddle,
    modelSphereDistance_eq_angle curvature hmiddle hlast, ← add_div]
  exact (div_le_div_iff_of_pos_right (Real.sqrt_pos.2 hcurvature)).2
    (InnerProductGeometry.angle_le_angle_add_angle first middle last)

theorem modelHingeDistance_eq_modelSphereDistance
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature firstRadius lastRadius : ℝ) (first last : V) :
    modelHingeDistance curvature firstRadius lastRadius first last =
      modelSphereDistance curvature
        (modelPolarPoint curvature firstRadius first)
        (modelPolarPoint curvature lastRadius last) := rfl

theorem modelHingeAngle_nonneg
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature firstRadius lastRadius : ℝ) (first last : V) :
    0 ≤ modelHingeAngle curvature firstRadius lastRadius first last :=
  Real.arccos_nonneg _

theorem modelHingeAngle_le_pi
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature firstRadius lastRadius : ℝ) (first last : V) :
    modelHingeAngle curvature firstRadius lastRadius first last ≤ Real.pi :=
  Real.arccos_le_pi _

theorem modelPolarPoint_inner_mem_Icc
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature firstRadius lastRadius : ℝ) (first last : V)
    (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1) :
    inner ℝ (modelPolarPoint curvature firstRadius first)
        (modelPolarPoint curvature lastRadius last) ∈ Icc (-1 : ℝ) 1 := by
  have habs := abs_real_inner_le_norm
    (modelPolarPoint curvature firstRadius first)
    (modelPolarPoint curvature lastRadius last)
  rw [modelPolarPoint_norm curvature firstRadius first hfirst,
    modelPolarPoint_norm curvature lastRadius last hlast] at habs
  simp only [mul_one, abs_le] at habs
  exact ⟨habs.1, habs.2⟩

theorem cos_mul_cos_gt_cos_of_pos_of_le
    {first last bound : ℝ}
    (hfirst : 0 < first) (hlast : 0 < last)
    (hfirstBound : first ≤ bound) (hlastBound : last ≤ bound)
    (hboundHalf : Real.pi / 2 < bound) (hboundPi : bound ≤ Real.pi) :
    Real.cos bound < Real.cos first * Real.cos last := by
  have hboundCos : Real.cos bound < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hboundHalf
      (hboundPi.trans_lt (by linarith [Real.pi_pos]))
  have hfirstPi : first ≤ Real.pi := hfirstBound.trans hboundPi
  have hlastPi : last ≤ Real.pi := hlastBound.trans hboundPi
  have hboundFirst : Real.cos bound ≤ Real.cos first :=
    Real.cos_le_cos_of_nonneg_of_le_pi hfirst.le hboundPi hfirstBound
  have hboundLast : Real.cos bound ≤ Real.cos last :=
    Real.cos_le_cos_of_nonneg_of_le_pi hlast.le hboundPi hlastBound
  have hfirstOne : Real.cos first < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hfirstPi hfirst
  have hlastOne : Real.cos last < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hlastPi hlast
  rcases le_total 0 (Real.cos first) with hfirstCos | hfirstCos
  · rcases le_total 0 (Real.cos last) with hlastCos | hlastCos
    · exact hboundCos.trans_le (mul_nonneg hfirstCos hlastCos)
    · rcases hfirstCos.eq_or_lt with hfirstZero | hfirstPositive
      · rw [← hfirstZero, zero_mul]
        exact hboundCos
      · rcases hlastCos.eq_or_lt with hlastZero | hlastNegative
        · rw [hlastZero, mul_zero]
          exact hboundCos
        · have hpositive : 0 <
              (1 - Real.cos first) * (-Real.cos last) :=
            mul_pos (sub_pos.mpr hfirstOne) (neg_pos.mpr hlastNegative)
          have hproductLast : Real.cos last < Real.cos first * Real.cos last := by
            nlinarith
          exact hboundLast.trans_lt hproductLast
  · rcases le_total 0 (Real.cos last) with hlastCos | hlastCos
    · rcases hfirstCos.eq_or_lt with hfirstZero | hfirstNegative
      · rw [hfirstZero, zero_mul]
        exact hboundCos
      · rcases hlastCos.eq_or_lt with hlastZero | hlastPositive
        · rw [← hlastZero, mul_zero]
          exact hboundCos
        · have hpositive : 0 <
              (1 - Real.cos last) * (-Real.cos first) :=
            mul_pos (sub_pos.mpr hlastOne) (neg_pos.mpr hfirstNegative)
          have hproductFirst : Real.cos first < Real.cos first * Real.cos last := by
            nlinarith
          exact hboundFirst.trans_lt hproductFirst
    · exact hboundCos.trans_le (mul_nonneg_of_nonpos_of_nonpos hfirstCos hlastCos)

theorem modelHingeDistance_lt_radius_of_inner_nonneg
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature firstRadius lastRadius bound : ℝ}
    (hcurvature : 0 < curvature)
    (hfirstPositive : 0 < firstRadius) (hlastPositive : 0 < lastRadius)
    (hfirstBound : firstRadius ≤ bound) (hlastBound : lastRadius ≤ bound)
    (hboundHalf : Real.pi / (2 * Real.sqrt curvature) < bound)
    (hboundPi : bound ≤ Real.pi / Real.sqrt curvature)
    {first last : V} (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hinnerNonnegative : 0 ≤ inner ℝ first last) :
    modelHingeDistance curvature firstRadius lastRadius first last < bound := by
  let scale := Real.sqrt curvature
  let firstAngle := scale * firstRadius
  let lastAngle := scale * lastRadius
  let boundAngle := scale * bound
  have hscale : 0 < scale := Real.sqrt_pos.2 hcurvature
  have hfirstAnglePositive : 0 < firstAngle := mul_pos hscale hfirstPositive
  have hlastAnglePositive : 0 < lastAngle := mul_pos hscale hlastPositive
  have hfirstAngleBound : firstAngle ≤ boundAngle :=
    mul_le_mul_of_nonneg_left hfirstBound hscale.le
  have hlastAngleBound : lastAngle ≤ boundAngle :=
    mul_le_mul_of_nonneg_left hlastBound hscale.le
  have hboundAngleHalf : Real.pi / 2 < boundAngle := by
    have hscaled := (div_lt_iff₀ (mul_pos (by norm_num) hscale)).mp hboundHalf
    dsimp only [boundAngle, scale]
    nlinarith
  have hboundAnglePi : boundAngle ≤ Real.pi := by
    have hscaled := (le_div_iff₀ hscale).mp hboundPi
    simpa only [boundAngle, scale, mul_comm] using hscaled
  have hcosProduct : Real.cos boundAngle <
      Real.cos firstAngle * Real.cos lastAngle :=
    cos_mul_cos_gt_cos_of_pos_of_le hfirstAnglePositive hlastAnglePositive
      hfirstAngleBound hlastAngleBound hboundAngleHalf hboundAnglePi
  have hfirstSin : 0 ≤ Real.sin firstAngle :=
    Real.sin_nonneg_of_nonneg_of_le_pi hfirstAnglePositive.le
      (hfirstAngleBound.trans hboundAnglePi)
  have hlastSin : 0 ≤ Real.sin lastAngle :=
    Real.sin_nonneg_of_nonneg_of_le_pi hlastAnglePositive.le
      (hlastAngleBound.trans hboundAnglePi)
  have hangularNonnegative :
      0 ≤ Real.sin firstAngle * Real.sin lastAngle * inner ℝ first last :=
    mul_nonneg (mul_nonneg hfirstSin hlastSin) hinnerNonnegative
  have hmodelInner : Real.cos boundAngle <
      inner ℝ (modelPolarPoint curvature firstRadius first)
        (modelPolarPoint curvature lastRadius last) := by
    rw [modelPolarPoint_inner]
    change Real.cos boundAngle <
      Real.cos firstAngle * Real.cos lastAngle +
        Real.sin firstAngle * Real.sin lastAngle * inner ℝ first last
    exact hcosProduct.trans_le (le_add_of_nonneg_right hangularNonnegative)
  have hinnerMem := modelPolarPoint_inner_mem_Icc curvature firstRadius lastRadius
    first last hfirstUnit hlastUnit
  have harccos := Real.arccos_lt_arccos (Real.neg_one_le_cos boundAngle)
    hmodelInner hinnerMem.2
  rw [Real.arccos_cos (by linarith [Real.pi_pos]) hboundAnglePi] at harccos
  unfold modelHingeDistance modelHingeAngle
  apply (div_lt_iff₀ hscale).2
  simpa only [scale, firstAngle, lastAngle, boundAngle, mul_comm] using harccos

theorem modelHingeDistance_lt_radius_of_inner_nonneg_of_threshold
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature firstRadius lastRadius radius : ℝ}
    (hcurvature : 0 < curvature)
    (hfirstPositive : 0 < firstRadius) (hlastPositive : 0 < lastRadius)
    (hfirstBound : firstRadius ≤ radius) (hlastBound : lastRadius ≤ radius)
    (hthreshold : Real.pi / (2 * Real.sqrt curvature) < radius)
    {first last : V} (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1)
    (hinner : 0 ≤ inner ℝ first last) :
    modelHingeDistance curvature firstRadius lastRadius first last < radius := by
  by_cases hupper : radius ≤ Real.pi / Real.sqrt curvature
  · exact modelHingeDistance_lt_radius_of_inner_nonneg hcurvature
      hfirstPositive hlastPositive hfirstBound hlastBound hthreshold hupper
        hfirst hlast hinner
  · have hmodelUpper : modelHingeDistance curvature firstRadius lastRadius
        first last ≤ Real.pi / Real.sqrt curvature := by
      unfold modelHingeDistance
      exact div_le_div_of_nonneg_right
        (modelHingeAngle_le_pi curvature firstRadius lastRadius first last)
        (Real.sqrt_nonneg _)
    exact hmodelUpper.trans_lt (lt_of_not_ge hupper)

theorem cos_modelHingeAngle
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature firstRadius lastRadius : ℝ) (first last : V)
    (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1) :
    Real.cos (modelHingeAngle curvature firstRadius lastRadius first last) =
      inner ℝ (modelPolarPoint curvature firstRadius first)
        (modelPolarPoint curvature lastRadius last) := by
  exact Real.cos_arccos
    (modelPolarPoint_inner_mem_Icc curvature firstRadius lastRadius first last
      hfirst hlast).1
    (modelPolarPoint_inner_mem_Icc curvature firstRadius lastRadius first last
      hfirst hlast).2

theorem modelHingeDistance_nonneg
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature firstRadius lastRadius : ℝ) (first last : V) :
    0 ≤ modelHingeDistance curvature firstRadius lastRadius first last := by
  exact div_nonneg (modelHingeAngle_nonneg curvature firstRadius lastRadius first last)
    (Real.sqrt_nonneg _)

@[simp] theorem sphericalInterpolation_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first last : V) {angle : ℝ} (hangle : Real.sin angle ≠ 0) :
    sphericalInterpolation first last angle 0 = first := by
  simp [sphericalInterpolation, hangle]

@[simp] theorem sphericalInterpolation_angle
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first last : V) {angle : ℝ} (hangle : Real.sin angle ≠ 0) :
    sphericalInterpolation first last angle angle = last := by
  simp [sphericalInterpolation, hangle]

theorem hasDerivAt_sphericalInterpolation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first last : V) (angle time : ℝ) :
    HasDerivAt (sphericalInterpolation first last angle)
      (sphericalInterpolationVelocity first last angle time) time := by
  have hfirst : HasDerivAt (fun current =>
      Real.sin (angle - current) / Real.sin angle)
      (-Real.cos (angle - time) / Real.sin angle) time := by
    simpa only [Pi.sub_apply, id_eq, zero_sub, mul_neg, mul_one] using
      (((hasDerivAt_const time angle).sub (hasDerivAt_id time)).sin.div_const
        (Real.sin angle))
  have hlast : HasDerivAt (fun current => Real.sin current / Real.sin angle)
      (Real.cos time / Real.sin angle) time :=
    (Real.hasDerivAt_sin time).div_const (Real.sin angle)
  exact (hfirst.smul_const first).add (hlast.smul_const last)

theorem sphericalInterpolation_contDiff
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first last : V) (angle : ℝ) :
    ContDiff ℝ ∞ (sphericalInterpolation first last angle) := by
  unfold sphericalInterpolation
  exact (((Real.contDiff_sin.comp
    (contDiff_const.sub contDiff_id)).div_const _).smul_const first).add
      ((Real.contDiff_sin.div_const _).smul_const last)

theorem sphericalInterpolationVelocity_norm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first last : V) {angle : ℝ} (hanglePositive : 0 < angle)
    (hanglePi : angle < Real.pi)
    (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1)
    (hinner : inner ℝ first last = Real.cos angle) (time : ℝ) :
    ‖sphericalInterpolationVelocity first last angle time‖ = 1 := by
  have hsinPositive : 0 < Real.sin angle :=
    Real.sin_pos_of_pos_of_lt_pi hanglePositive hanglePi
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  unfold sphericalInterpolationVelocity
  rw [norm_add_sq_real]
  simp only [norm_smul, hfirst, hlast,
    mul_one, real_inner_smul_left, real_inner_smul_right, hinner,
    Real.norm_eq_abs]
  rw [sq_abs, sq_abs]
  field_simp [ne_of_gt hsinPositive]
  rw [Real.cos_sub]
  have htimeTrig := Real.sin_sq_add_cos_sq time
  have hangleTrig := Real.sin_sq_add_cos_sq angle
  ring_nf at htimeTrig hangleTrig ⊢
  nlinarith

theorem sphericalInterpolation_norm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first last : V) {angle : ℝ} (hanglePositive : 0 < angle)
    (hanglePi : angle < Real.pi)
    (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1)
    (hinner : inner ℝ first last = Real.cos angle) (time : ℝ) :
    ‖sphericalInterpolation first last angle time‖ = 1 := by
  have hsinPositive : 0 < Real.sin angle :=
    Real.sin_pos_of_pos_of_lt_pi hanglePositive hanglePi
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  unfold sphericalInterpolation
  rw [norm_add_sq_real]
  simp only [norm_smul, hfirst, hlast, mul_one, real_inner_smul_left,
    real_inner_smul_right, hinner, Real.norm_eq_abs]
  rw [sq_abs, sq_abs]
  field_simp [ne_of_gt hsinPositive]
  rw [Real.sin_sub]
  have htimeTrig := Real.sin_sq_add_cos_sq time
  have hangleTrig := Real.sin_sq_add_cos_sq angle
  ring_nf at htimeTrig hangleTrig ⊢
  nlinarith

theorem sphericalInterpolation_inner
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first last : V) {angle : ℝ} (hanglePositive : 0 < angle)
    (hanglePi : angle < Real.pi)
    (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1)
    (hinner : inner ℝ first last = Real.cos angle)
    (firstTime lastTime : ℝ) :
    inner ℝ (sphericalInterpolation first last angle firstTime)
        (sphericalInterpolation first last angle lastTime) =
      Real.cos (lastTime - firstTime) := by
  have hsinPositive : 0 < Real.sin angle :=
    Real.sin_pos_of_pos_of_lt_pi hanglePositive hanglePi
  have hinner' : inner ℝ last first = Real.cos angle := by
    rw [real_inner_comm, hinner]
  unfold sphericalInterpolation
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hfirst, hlast, one_pow,
    hinner, hinner']
  field_simp [ne_of_gt hsinPositive]
  rw [Real.sin_sub, Real.sin_sub, Real.cos_sub]
  ring_nf
  rw [Real.sin_sq angle]
  ring

theorem modelSphereDistance_sphericalInterpolation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature : ℝ) (first last : ModelPolarAmbient V)
    {angle : ℝ} (hanglePositive : 0 < angle) (hanglePi : angle < Real.pi)
    (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1)
    (hinner : inner ℝ first last = Real.cos angle)
    {firstTime lastTime : ℝ} (htimes : 0 ≤ lastTime - firstTime)
    (hspan : lastTime - firstTime ≤ Real.pi) :
    modelSphereDistance curvature
        (sphericalInterpolation first last angle firstTime)
        (sphericalInterpolation first last angle lastTime) =
      (lastTime - firstTime) / Real.sqrt curvature := by
  rw [modelSphereDistance,
    sphericalInterpolation_inner first last hanglePositive hanglePi
      hfirst hlast hinner firstTime lastTime,
    Real.arccos_cos htimes hspan]

theorem modelSphereDistance_sphericalInterpolation_add
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature : ℝ) (first last : ModelPolarAmbient V)
    {angle : ℝ} (hanglePositive : 0 < angle) (hanglePi : angle < Real.pi)
    (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1)
    (hinner : inner ℝ first last = Real.cos angle)
    {firstTime middleTime lastTime : ℝ}
    (hfirstMiddle : firstTime ≤ middleTime)
    (hmiddleLast : middleTime ≤ lastTime)
    (hspan : lastTime - firstTime ≤ Real.pi) :
    modelSphereDistance curvature
        (sphericalInterpolation first last angle firstTime)
        (sphericalInterpolation first last angle lastTime) =
      modelSphereDistance curvature
          (sphericalInterpolation first last angle firstTime)
          (sphericalInterpolation first last angle middleTime) +
        modelSphereDistance curvature
          (sphericalInterpolation first last angle middleTime)
          (sphericalInterpolation first last angle lastTime) := by
  have hwhole := modelSphereDistance_sphericalInterpolation curvature first last
    hanglePositive hanglePi hfirst hlast hinner
    (firstTime := firstTime) (lastTime := lastTime)
    (sub_nonneg.mpr (hfirstMiddle.trans hmiddleLast)) hspan
  have hleft := modelSphereDistance_sphericalInterpolation curvature first last
    hanglePositive hanglePi hfirst hlast hinner
    (firstTime := firstTime) (lastTime := middleTime)
    (sub_nonneg.mpr hfirstMiddle) (by linarith)
  have hright := modelSphereDistance_sphericalInterpolation curvature first last
    hanglePositive hanglePi hfirst hlast hinner
    (firstTime := middleTime) (lastTime := lastTime)
    (sub_nonneg.mpr hmiddleLast) (by linarith)
  rw [hwhole, hleft, hright]
  ring

noncomputable def modelPolarRadius
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature : ℝ) (point : ModelPolarAmbient V) : ℝ :=
  Real.arccos point.fst / Real.sqrt curvature

noncomputable def modelPolarDirection
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (point : ModelPolarAmbient V) : V :=
  ‖point.snd‖⁻¹ • point.snd

lemma modelPolarAmbient_snd_norm_pos
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (point : ModelPolarAmbient V) (hnorm : ‖point‖ = 1)
    (hfstPositive : 0 < point.fst) (hfst : point.fst < 1) :
    0 < ‖point.snd‖ := by
  have hsum := WithLp.prod_norm_sq_eq_of_L2 point
  rw [hnorm] at hsum
  simp only [one_pow, Real.norm_eq_abs, sq_abs] at hsum
  by_contra hnot
  have hzero : ‖point.snd‖ = 0 := le_antisymm (le_of_not_gt hnot) (norm_nonneg _)
  rw [hzero, zero_pow (by norm_num), add_zero] at hsum
  nlinarith

lemma modelPolarDirection_norm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (point : ModelPolarAmbient V) (hsnd : 0 < ‖point.snd‖) :
    ‖modelPolarDirection point‖ = 1 := by
  rw [modelPolarDirection, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hsnd, inv_mul_cancel₀ hsnd.ne']

lemma modelPolarRadius_pos
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (point : ModelPolarAmbient V) (hfst : point.fst < 1) :
    0 < modelPolarRadius curvature point := by
  exact div_pos (Real.arccos_pos.2 hfst) (Real.sqrt_pos.2 hcurvature)

lemma modelPolarRadius_lt_pi_div_two_div_sqrt
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (point : ModelPolarAmbient V) (hfst : 0 < point.fst) :
    modelPolarRadius curvature point < Real.pi / 2 / Real.sqrt curvature := by
  exact (div_lt_div_iff_of_pos_right (Real.sqrt_pos.2 hcurvature)).2
    (Real.arccos_lt_pi_div_two.2 hfst)

lemma modelPolarPoint_recover
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (point : ModelPolarAmbient V) (hnorm : ‖point‖ = 1)
    (hfstPositive : 0 < point.fst) (hfst : point.fst < 1) :
    modelPolarPoint curvature (modelPolarRadius curvature point)
      (modelPolarDirection point) = point := by
  let angle := Real.arccos point.fst
  have hsqrtPositive : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hscale : Real.sqrt curvature * modelPolarRadius curvature point = angle := by
    dsimp only [modelPolarRadius, angle]
    field_simp
  have hbounds : point.fst ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith
  have hcos : Real.cos angle = point.fst := by
    exact Real.cos_arccos hbounds.1 hbounds.2
  have hsum := WithLp.prod_norm_sq_eq_of_L2 point
  rw [hnorm] at hsum
  simp only [one_pow, Real.norm_eq_abs, sq_abs] at hsum
  have hsinNonnegative : 0 ≤ Real.sin angle := by
    dsimp only [angle]
    rw [Real.sin_arccos]
    positivity
  have hsinNorm : Real.sin angle = ‖point.snd‖ := by
    apply (sq_eq_sq₀ hsinNonnegative (norm_nonneg _)).mp
    nlinarith [Real.sin_sq_add_cos_sq angle]
  have hsndPositive : 0 < ‖point.snd‖ :=
    modelPolarAmbient_snd_norm_pos point hnorm hfstPositive hfst
  apply (WithLp.ext_iff 2).2
  apply Prod.ext
  · change Real.cos (Real.sqrt curvature * modelPolarRadius curvature point) =
      point.fst
    rw [hscale, hcos]
  · change Real.sin (Real.sqrt curvature * modelPolarRadius curvature point) •
        modelPolarDirection point = point.snd
    rw [hscale, hsinNorm, modelPolarDirection,
      ← mul_smul, mul_inv_cancel₀ hsndPositive.ne', one_smul]

noncomputable def sphericalInterpolationHeight
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first last : ModelPolarAmbient V) (angle time : ℝ) : ℝ :=
  Real.sin (angle - time) / Real.sin angle * first.fst +
    Real.sin time / Real.sin angle * last.fst

noncomputable def sphericalInterpolationHorizontal
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first last : ModelPolarAmbient V) (angle time : ℝ) : V :=
  (Real.sin (angle - time) / Real.sin angle) • first.snd +
    (Real.sin time / Real.sin angle) • last.snd

noncomputable def sphericalInterpolationRadius
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature : ℝ) (first last : ModelPolarAmbient V) (angle time : ℝ) : ℝ :=
  Real.arccos (sphericalInterpolationHeight first last angle time) /
    Real.sqrt curvature

noncomputable def sphericalInterpolationDirection
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first last : ModelPolarAmbient V) (angle time : ℝ) : V :=
  ‖sphericalInterpolationHorizontal first last angle time‖⁻¹ •
    sphericalInterpolationHorizontal first last angle time

@[simp] theorem sphericalInterpolation_fst
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first last : ModelPolarAmbient V) (angle time : ℝ) :
    (sphericalInterpolation first last angle time).fst =
      sphericalInterpolationHeight first last angle time := by
  rfl

@[simp] theorem sphericalInterpolation_snd
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first last : ModelPolarAmbient V) (angle time : ℝ) :
    (sphericalInterpolation first last angle time).snd =
      sphericalInterpolationHorizontal first last angle time := by
  rfl

attribute [-instance] RCLike.toInnerProductSpaceReal RCLike.innerProductSpace
  NormedAlgebra.toNormedSpace

lemma sphericalInterpolationRadius_differentiableAt
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature : ℝ) (first last : ModelPolarAmbient V) (angle time : ℝ)
    (hheightNeg : sphericalInterpolationHeight first last angle time ≠ -1)
    (hheightOne : sphericalInterpolationHeight first last angle time ≠ 1) :
    DifferentiableAt ℝ (sphericalInterpolationRadius curvature first last angle)
      time := by
  have hheight : DifferentiableAt ℝ
      (sphericalInterpolationHeight first last angle) time := by
    unfold sphericalInterpolationHeight
    fun_prop
  have harccosBase : DifferentiableAt ℝ Real.arccos
      (sphericalInterpolationHeight first last angle time) :=
    Real.differentiableAt_arccos.2 ⟨hheightNeg, hheightOne⟩
  have harccos := harccosBase.comp time hheight
  have hfunctions :
      ((Real.sqrt curvature)⁻¹ •
        (Real.arccos ∘ sphericalInterpolationHeight first last angle)) =
      sphericalInterpolationRadius curvature first last angle := by
    funext current
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul,
      sphericalInterpolationRadius, div_eq_mul_inv, mul_comm]
  rw [← hfunctions]
  exact harccos.const_smul (Real.sqrt curvature)⁻¹

attribute [instance] RCLike.toInnerProductSpaceReal RCLike.innerProductSpace
  NormedAlgebra.toNormedSpace

lemma sphericalInterpolationDirection_differentiableAt
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first last : ModelPolarAmbient V) (angle time : ℝ)
    (hhorizontal : sphericalInterpolationHorizontal first last angle time ≠ 0) :
    DifferentiableAt ℝ (sphericalInterpolationDirection first last angle) time := by
  have hhorizontalDifferentiable : DifferentiableAt ℝ
      (sphericalInterpolationHorizontal first last angle) time := by
    unfold sphericalInterpolationHorizontal
    fun_prop
  have hnormDifferentiable : DifferentiableAt ℝ
      (fun current => ‖sphericalInterpolationHorizontal first last angle current‖)
      time := hhorizontalDifferentiable.norm ℝ hhorizontal
  have hnormNe : ‖sphericalInterpolationHorizontal first last angle time‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hhorizontal
  exact hnormDifferentiable.inv hnormNe |>.smul hhorizontalDifferentiable

lemma inner_deriv_normalizedPath_eq_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (path : ℝ → V) (time : ℝ) (hpath : DifferentiableAt ℝ path time)
    (hne : path time ≠ 0) :
    inner ℝ (deriv (fun current => ‖path current‖⁻¹ • path current) time)
      (‖path time‖⁻¹ • path time) = 0 := by
  let direction : ℝ → V := fun current => ‖path current‖⁻¹ • path current
  have hnormDifferentiable : DifferentiableAt ℝ (fun current => ‖path current‖)
      time := hpath.norm ℝ hne
  have hnormNe : ‖path time‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hdirectionDifferentiable : DifferentiableAt ℝ direction time :=
    (hnormDifferentiable.inv hnormNe).smul hpath
  have hdirectionHas : HasDerivAt direction (deriv direction time) time :=
    hdirectionDifferentiable.hasDerivAt
  have hpathNe : ∀ᶠ current in 𝓝 time, path current ≠ 0 :=
    hpath.continuousAt.eventually_ne hne
  have hdirectionUnit : ∀ᶠ current in 𝓝 time, ‖direction current‖ = 1 := by
    filter_upwards [hpathNe] with current hcurrent
    have hnormPos : 0 < ‖path current‖ := norm_pos_iff.mpr hcurrent
    dsimp only [direction]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnormPos,
      inv_mul_cancel₀ hnormPos.ne']
  have hinnerEventually :
      (fun current => inner ℝ (direction current) (direction current)) =ᶠ[𝓝 time]
        fun _ => (1 : ℝ) := by
    filter_upwards [hdirectionUnit] with current hcurrent
    rw [real_inner_self_eq_norm_sq, hcurrent]
    norm_num
  have hinnerHas := hdirectionHas.inner ℝ hdirectionHas
  have hinnerZero : HasDerivAt
      (fun current => inner ℝ (direction current) (direction current)) 0 time :=
    (hasDerivAt_const time (1 : ℝ)).congr_of_eventuallyEq hinnerEventually
  have hsum := hinnerHas.unique hinnerZero
  change inner ℝ (deriv direction time) (direction time) = 0
  rw [real_inner_comm]
  rw [real_inner_comm (direction time) (deriv direction time)] at hsum
  linarith


theorem deriv_normalized_linearCombination_ne_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first last : V) (hlinear : LinearIndependent ℝ ![first, last])
    (firstCoefficient lastCoefficient : ℝ → ℝ)
    (firstDerivative lastDerivative time : ℝ)
    (hfirst : HasDerivAt firstCoefficient firstDerivative time)
    (hlast : HasDerivAt lastCoefficient lastDerivative time)
    (hpath : firstCoefficient time • first + lastCoefficient time • last ≠ 0)
    (hdeterminant :
      firstCoefficient time * lastDerivative -
        firstDerivative * lastCoefficient time ≠ 0) :
    deriv (fun current =>
      ‖firstCoefficient current • first + lastCoefficient current • last‖⁻¹ •
        (firstCoefficient current • first + lastCoefficient current • last)) time ≠ 0 := by
  let path : ℝ → V := fun current =>
    firstCoefficient current • first + lastCoefficient current • last
  let direction : ℝ → V := fun current => ‖path current‖⁻¹ • path current
  have hpathHas : HasDerivAt path
      (firstDerivative • first + lastDerivative • last) time :=
    (hfirst.smul_const first).add (hlast.smul_const last)
  have hpathDifferentiable : DifferentiableAt ℝ path time := hpathHas.differentiableAt
  have hnormDifferentiable : DifferentiableAt ℝ (fun current => ‖path current‖) time :=
    hpathDifferentiable.norm ℝ hpath
  have hnormNe : ‖path time‖ ≠ 0 := norm_ne_zero_iff.mpr hpath
  have hdirectionDifferentiable : DifferentiableAt ℝ direction time :=
    (hnormDifferentiable.inv hnormNe).smul hpathDifferentiable
  change deriv direction time ≠ 0
  intro hdirectionZero
  have hdirectionHas : HasDerivAt direction 0 time := by
    simpa only [hdirectionZero] using hdirectionDifferentiable.hasDerivAt
  have hnormHas : HasDerivAt (fun current => ‖path current‖)
      (deriv (fun current => ‖path current‖) time) time :=
    hnormDifferentiable.hasDerivAt
  have hreconstruct :
      (fun current => ‖path current‖ • direction current) =ᶠ[𝓝 time] path := by
    have hpathEventually : ∀ᶠ current in 𝓝 time, path current ≠ 0 :=
      hpathHas.continuousAt.eventually_ne hpath
    filter_upwards [hpathEventually] with current hcurrent
    have hnormCurrent : ‖path current‖ ≠ 0 := norm_ne_zero_iff.mpr hcurrent
    dsimp only [direction]
    rw [← mul_smul, mul_inv_cancel₀ hnormCurrent, one_smul]
  have hreconstructedHas : HasDerivAt path
      (deriv (fun current => ‖path current‖) time • direction time) time := by
    have hproduct := hnormHas.smul hdirectionHas
    simpa only [smul_zero, zero_add] using
      hproduct.congr_of_eventuallyEq hreconstruct.symm
  have hderivativeEquality := hpathHas.unique hreconstructedHas
  let scale := deriv (fun current => ‖path current‖) time * ‖path time‖⁻¹
  have hcoefficientEquality :
      firstDerivative • first + lastDerivative • last =
        (scale * firstCoefficient time) • first +
          (scale * lastCoefficient time) • last := by
    rw [hderivativeEquality]
    dsimp only [direction, scale, path]
    simp only [smul_add, smul_smul]
    congr 1 <;> ring_nf
  have hcoefficients := hlinear.eq_of_pair hcoefficientEquality
  apply hdeterminant
  rw [hcoefficients.1, hcoefficients.2]
  ring

theorem linearIndependent_unit_pair_of_ne_of_ne_neg
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {first last : V} (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hne : first ≠ last) (hneNeg : first ≠ -last) :
    LinearIndependent ℝ ![first, last] := by
  have hfirstNe : first ≠ 0 := by
    exact fun hzero => by simp only [hzero, norm_zero, zero_ne_one] at hfirstUnit
  rw [LinearIndependent.pair_iff' hfirstNe]
  intro scalar hscalar
  have habs : |scalar| = 1 := by
    have hnorm := congrArg norm hscalar
    rw [norm_smul, hfirstUnit, hlastUnit, mul_one, Real.norm_eq_abs] at hnorm
    exact hnorm
  have hsquare : scalar * scalar = 1 := by
    have := (abs_eq_iff_mul_self_eq (a := scalar) (b := (1 : ℝ))).mp
      (by simpa using habs)
    simpa using this
  have hcases : scalar = 1 ∨ scalar = -1 := by
    rcases le_total 0 scalar with hnonnegative | hnonpositive
    · exact Or.inl (by nlinarith)
    · exact Or.inr (by nlinarith)
  rcases hcases with rfl | rfl
  · simp only [one_smul] at hscalar
    exact hne hscalar
  · simp only [neg_smul, one_smul] at hscalar
    apply hneNeg
    simpa using congrArg Neg.neg hscalar

theorem sphericalInterpolationDirection_deriv_ne_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature firstRadius lastRadius : ℝ) (first last : V)
    {angle time : ℝ} (hanglePositive : 0 < angle) (hanglePi : angle < Real.pi)
    (hlinear : LinearIndependent ℝ ![first, last])
    (hfirstSin : 0 < Real.sin (Real.sqrt curvature * firstRadius))
    (hlastSin : 0 < Real.sin (Real.sqrt curvature * lastRadius))
    (hhorizontal : sphericalInterpolationHorizontal
      (modelPolarPoint curvature firstRadius first)
      (modelPolarPoint curvature lastRadius last) angle time ≠ 0) :
    deriv (sphericalInterpolationDirection
      (modelPolarPoint curvature firstRadius first)
      (modelPolarPoint curvature lastRadius last) angle) time ≠ 0 := by
  let firstCoefficient : ℝ → ℝ := fun current =>
    Real.sin (angle - current) / Real.sin angle *
      Real.sin (Real.sqrt curvature * firstRadius)
  let lastCoefficient : ℝ → ℝ := fun current =>
    Real.sin current / Real.sin angle *
      Real.sin (Real.sqrt curvature * lastRadius)
  let firstDerivative := -Real.cos (angle - time) / Real.sin angle *
    Real.sin (Real.sqrt curvature * firstRadius)
  let lastDerivative := Real.cos time / Real.sin angle *
    Real.sin (Real.sqrt curvature * lastRadius)
  have hsinAngle : 0 < Real.sin angle :=
    Real.sin_pos_of_pos_of_lt_pi hanglePositive hanglePi
  have hfirstDerivative : HasDerivAt firstCoefficient firstDerivative time := by
    dsimp only [firstCoefficient, firstDerivative]
    have hbase : HasDerivAt (fun current =>
        Real.sin (angle - current) / Real.sin angle)
        (-Real.cos (angle - time) / Real.sin angle) time := by
      simpa only [Pi.sub_apply, id_eq, zero_sub, mul_neg, mul_one] using
        (((hasDerivAt_const time angle).sub (hasDerivAt_id time)).sin.div_const
          (Real.sin angle))
    exact hbase.mul_const (Real.sin (Real.sqrt curvature * firstRadius))
  have hlastDerivative : HasDerivAt lastCoefficient lastDerivative time := by
    dsimp only [lastCoefficient, lastDerivative]
    exact (Real.hasDerivAt_sin time).div_const (Real.sin angle) |>.mul_const
      (Real.sin (Real.sqrt curvature * lastRadius))
  have hpath : firstCoefficient time • first + lastCoefficient time • last ≠ 0 := by
    simpa only [firstCoefficient, lastCoefficient, sphericalInterpolationHorizontal,
      modelPolarPoint_snd, smul_smul] using hhorizontal
  have hdeterminant :
      firstCoefficient time * lastDerivative -
        firstDerivative * lastCoefficient time ≠ 0 := by
    apply ne_of_gt
    have hidentity :
        Real.sin (angle - time) * Real.cos time +
          Real.cos (angle - time) * Real.sin time = Real.sin angle := by
      rw [← Real.sin_add]
      congr 1
      ring
    dsimp only [firstCoefficient, lastCoefficient, firstDerivative, lastDerivative]
    field_simp [hsinAngle.ne']
    nlinarith [mul_pos hfirstSin hlastSin]
  have hderivative := deriv_normalized_linearCombination_ne_zero first last
    hlinear firstCoefficient lastCoefficient firstDerivative lastDerivative time
      hfirstDerivative hlastDerivative hpath hdeterminant
  have hfunctions : sphericalInterpolationDirection
      (modelPolarPoint curvature firstRadius first)
      (modelPolarPoint curvature lastRadius last) angle = fun current =>
        ‖firstCoefficient current • first + lastCoefficient current • last‖⁻¹ •
          (firstCoefficient current • first + lastCoefficient current • last) := by
    funext current
    simp only [sphericalInterpolationDirection, sphericalInterpolationHorizontal,
      modelPolarPoint_snd, smul_smul, firstCoefficient, lastCoefficient]
  rw [hfunctions]
  exact hderivative


theorem modelPolarPoint_sphericalInterpolation_recover
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (first last : ModelPolarAmbient V) {angle : ℝ}
    (hanglePositive : 0 < angle) (hanglePi : angle < Real.pi)
    (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1)
    (hinner : inner ℝ first last = Real.cos angle)
    (time : ℝ)
    (hheightPositive : 0 < sphericalInterpolationHeight first last angle time)
    (hheight : sphericalInterpolationHeight first last angle time < 1) :
    modelPolarPoint curvature
        (sphericalInterpolationRadius curvature first last angle time)
        (sphericalInterpolationDirection first last angle time) =
      sphericalInterpolation first last angle time := by
  have hnorm := sphericalInterpolation_norm first last hanglePositive hanglePi
    hfirst hlast hinner time
  change modelPolarPoint curvature
      (modelPolarRadius curvature (sphericalInterpolation first last angle time))
      (modelPolarDirection (sphericalInterpolation first last angle time)) = _
  exact modelPolarPoint_recover hcurvature _ hnorm hheightPositive hheight

theorem modelPolarVelocity_sphericalInterpolation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (first last : ModelPolarAmbient V) {angle : ℝ}
    (hanglePositive : 0 < angle) (hanglePi : angle < Real.pi)
    (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1)
    (hinner : inner ℝ first last = Real.cos angle)
    (time : ℝ)
    (hheightPositive : 0 < sphericalInterpolationHeight first last angle time)
    (hheight : sphericalInterpolationHeight first last angle time < 1) :
    modelPolarVelocity curvature
        (sphericalInterpolationRadius curvature first last angle time)
        (sphericalInterpolationDirection first last angle time)
        (deriv (sphericalInterpolationRadius curvature first last angle) time)
        (deriv (sphericalInterpolationDirection first last angle) time) =
      sphericalInterpolationVelocity first last angle time := by
  let ambientPath := sphericalInterpolation first last angle
  let radiusPath := sphericalInterpolationRadius curvature first last angle
  let directionPath := sphericalInterpolationDirection first last angle
  have hambientDifferentiable : DifferentiableAt ℝ ambientPath time :=
    (sphericalInterpolation_contDiff first last angle).differentiable
      (by norm_num) time
  have hnorm := sphericalInterpolation_norm first last hanglePositive hanglePi
    hfirst hlast hinner time
  have hhorizontalNorm : 0 <
      ‖sphericalInterpolationHorizontal first last angle time‖ := by
    simpa only [← sphericalInterpolation_snd] using
      modelPolarAmbient_snd_norm_pos (ambientPath time) hnorm
        hheightPositive hheight
  have hheightDifferentiable : DifferentiableAt ℝ
      (sphericalInterpolationHeight first last angle) time := by
    unfold sphericalInterpolationHeight
    fun_prop
  have hheightNear : ∀ᶠ current in 𝓝 time,
      sphericalInterpolationHeight first last angle current ∈ Ioo (0 : ℝ) 1 :=
    hheightDifferentiable.continuousAt
      (isOpen_Ioo.mem_nhds ⟨hheightPositive, hheight⟩)
  have hradiusDifferentiable : DifferentiableAt ℝ radiusPath time :=
    sphericalInterpolationRadius_differentiableAt curvature first last angle time
      (by linarith) (by linarith)
  have hdirectionDifferentiable : DifferentiableAt ℝ directionPath time :=
    sphericalInterpolationDirection_differentiableAt first last angle time
      (norm_pos_iff.mp hhorizontalNorm)
  have hmodelDerivative := hasDerivAt_modelPolarPoint curvature radiusPath
    directionPath time (deriv radiusPath time) (deriv directionPath time)
      hradiusDifferentiable.hasDerivAt hdirectionDifferentiable.hasDerivAt
  have hrecoverNear :
      (fun current => modelPolarPoint curvature (radiusPath current)
        (directionPath current)) =ᶠ[𝓝 time] ambientPath := by
    filter_upwards [hheightNear] with current hcurrent
    exact modelPolarPoint_sphericalInterpolation_recover hcurvature first last
      hanglePositive hanglePi hfirst hlast hinner current hcurrent.1 hcurrent.2
  have hmodelAsAmbient :=
    hmodelDerivative.congr_of_eventuallyEq hrecoverNear.symm
  exact hmodelAsAmbient.unique
    (hasDerivAt_sphericalInterpolation first last angle time)

theorem sphericalInterpolation_modelSpeed
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (first last : ModelPolarAmbient V) {angle : ℝ}
    (hanglePositive : 0 < angle) (hanglePi : angle < Real.pi)
    (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1)
    (hinner : inner ℝ first last = Real.cos angle)
    (time : ℝ)
    (hheightPositive : 0 < sphericalInterpolationHeight first last angle time)
    (hheight : sphericalInterpolationHeight first last angle time < 1) :
    Real.sqrt
        ((deriv (sphericalInterpolationRadius curvature first last angle) time) ^ 2 +
          (sn curvature
              (sphericalInterpolationRadius curvature first last angle time) *
            ‖deriv (sphericalInterpolationDirection first last angle) time‖) ^ 2) =
      1 / Real.sqrt curvature := by
  let ambientPath := sphericalInterpolation first last angle
  let radiusPath := sphericalInterpolationRadius curvature first last angle
  let directionPath := sphericalInterpolationDirection first last angle
  let horizontalPath := sphericalInterpolationHorizontal first last angle
  have hnorm := sphericalInterpolation_norm first last hanglePositive hanglePi
    hfirst hlast hinner time
  have hhorizontalNorm : 0 < ‖horizontalPath time‖ := by
    simpa only [horizontalPath, ← sphericalInterpolation_snd] using
      modelPolarAmbient_snd_norm_pos (ambientPath time) hnorm
        hheightPositive hheight
  have hdirectionUnit : ‖directionPath time‖ = 1 := by
    change ‖modelPolarDirection (ambientPath time)‖ = 1
    exact modelPolarDirection_norm (ambientPath time) hhorizontalNorm
  have hhorizontalDifferentiable : DifferentiableAt ℝ horizontalPath time := by
    change DifferentiableAt ℝ (sphericalInterpolationHorizontal first last angle) time
    unfold sphericalInterpolationHorizontal
    fun_prop
  have horthogonal : inner ℝ (deriv directionPath time) (directionPath time) = 0 := by
    exact inner_deriv_normalizedPath_eq_zero horizontalPath time
      hhorizontalDifferentiable (norm_pos_iff.mp hhorizontalNorm)
  have hscaled := modelPolarVelocity_scaled_norm_sq hcurvature
    (radiusPath time) (directionPath time) (deriv radiusPath time)
      (deriv directionPath time) hdirectionUnit horthogonal
  have hvelocity := modelPolarVelocity_sphericalInterpolation hcurvature first last
    hanglePositive hanglePi hfirst hlast hinner time hheightPositive hheight
  rw [hvelocity, sphericalInterpolationVelocity_norm first last hanglePositive
    hanglePi hfirst hlast hinner time, one_pow] at hscaled
  rw [hscaled.symm, Real.sqrt_div (by norm_num), Real.sqrt_one]

attribute [-instance] RCLike.toInnerProductSpaceReal RCLike.innerProductSpace
  NormedAlgebra.toNormedSpace

lemma sphericalInterpolationRadius_contDiffOn
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature : ℝ) (first last : ModelPolarAmbient V) (angle : ℝ)
    (interval : Set ℝ)
    (hheight : ∀ time ∈ interval,
      sphericalInterpolationHeight first last angle time ∈ Ioo (-1 : ℝ) 1) :
    ContDiffOn ℝ 1 (sphericalInterpolationRadius curvature first last angle)
      interval := by
  intro time htime
  have hheightContDiff : ContDiffAt ℝ 1
      (sphericalInterpolationHeight first last angle) time := by
    unfold sphericalInterpolationHeight
    fun_prop
  have harccos := (Real.contDiffAt_arccos
    (ne_of_gt (hheight time htime).1) (ne_of_lt (hheight time htime).2)).comp
      time hheightContDiff
  have hfunctions :
      ((Real.sqrt curvature)⁻¹ •
        (Real.arccos ∘ sphericalInterpolationHeight first last angle)) =
      sphericalInterpolationRadius curvature first last angle := by
    funext current
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul,
      sphericalInterpolationRadius, div_eq_mul_inv, mul_comm]
  rw [← hfunctions]
  exact (harccos.const_smul (Real.sqrt curvature)⁻¹).contDiffWithinAt

attribute [instance] RCLike.toInnerProductSpaceReal RCLike.innerProductSpace
  NormedAlgebra.toNormedSpace

lemma sphericalInterpolationDirection_contDiffOn
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first last : ModelPolarAmbient V) (angle : ℝ) (interval : Set ℝ)
    (hhorizontal : ∀ time ∈ interval,
      sphericalInterpolationHorizontal first last angle time ≠ 0) :
    ContDiffOn ℝ 1 (sphericalInterpolationDirection first last angle)
      interval := by
  intro time htime
  have hhorizontalContDiff : ContDiffAt ℝ 1
      (sphericalInterpolationHorizontal first last angle) time := by
    unfold sphericalInterpolationHorizontal
    fun_prop
  have hnormContDiff : ContDiffAt ℝ 1
      (fun current => ‖sphericalInterpolationHorizontal first last angle current‖)
      time := hhorizontalContDiff.norm ℝ (hhorizontal time htime)
  have hnormNe : ‖sphericalInterpolationHorizontal first last angle time‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (hhorizontal time htime)
  exact ((hnormContDiff.inv hnormNe).smul hhorizontalContDiff).contDiffWithinAt

lemma modelPolarRadius_modelPolarPoint
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {radius : ℝ} (hradiusNonnegative : 0 ≤ radius)
    (hradius : radius ≤ Real.pi / Real.sqrt curvature) (direction : V) :
    modelPolarRadius curvature (modelPolarPoint curvature radius direction) =
      radius := by
  have hsqrtPositive : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hangleNonnegative : 0 ≤ Real.sqrt curvature * radius :=
    mul_nonneg hsqrtPositive.le hradiusNonnegative
  have hangle : Real.sqrt curvature * radius ≤ Real.pi := by
    simpa only [mul_comm] using (le_div_iff₀ hsqrtPositive).mp hradius
  unfold modelPolarRadius
  rw [modelPolarPoint_fst, Real.arccos_cos hangleNonnegative hangle]
  field_simp

lemma modelPolarDirection_modelPolarPoint
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {radius : ℝ} (hradiusPositive : 0 < radius)
    (hradius : radius < Real.pi / Real.sqrt curvature)
    (direction : V) (hdirection : ‖direction‖ = 1) :
    modelPolarDirection (modelPolarPoint curvature radius direction) =
      direction := by
  have hsqrtPositive : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hanglePositive : 0 < Real.sqrt curvature * radius :=
    mul_pos hsqrtPositive hradiusPositive
  have hangle : Real.sqrt curvature * radius < Real.pi := by
    simpa only [mul_comm] using (lt_div_iff₀ hsqrtPositive).mp hradius
  have hsinPositive := Real.sin_pos_of_pos_of_lt_pi hanglePositive hangle
  unfold modelPolarDirection
  rw [modelPolarPoint_snd, norm_smul, hdirection, mul_one, Real.norm_eq_abs,
    abs_of_pos hsinPositive, ← mul_smul, inv_mul_cancel₀ hsinPositive.ne', one_smul]

theorem sphericalInterpolationHeight_pos
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first last : ModelPolarAmbient V) {angle time : ℝ}
    (hanglePositive : 0 < angle) (hanglePi : angle < Real.pi)
    (hfirst : 0 < first.fst) (hlast : 0 < last.fst)
    (htime : time ∈ Icc (0 : ℝ) angle) :
    0 < sphericalInterpolationHeight first last angle time := by
  have hsinAngle : 0 < Real.sin angle :=
    Real.sin_pos_of_pos_of_lt_pi hanglePositive hanglePi
  have hfirstCoefficient : 0 ≤ Real.sin (angle - time) / Real.sin angle := by
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [htime.2]) (by linarith [htime.1, hanglePi])) hsinAngle.le
  rcases htime.1.eq_or_lt with rfl | htimePositive
  · simp [sphericalInterpolationHeight, hsinAngle.ne', hfirst]
  · have hsecondCoefficient : 0 < Real.sin time / Real.sin angle := by
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi htimePositive
        (htime.2.trans_lt hanglePi)) hsinAngle
    unfold sphericalInterpolationHeight
    nlinarith [mul_pos hsecondCoefficient hlast,
      mul_nonneg hfirstCoefficient hfirst.le]

theorem sphericalInterpolationHorizontal_ne_zero_of_inner_gt_neg_one
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature firstRadius lastRadius : ℝ) (first last : V)
    {angle time : ℝ} (hanglePositive : 0 < angle) (hanglePi : angle < Real.pi)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hinner : -1 < inner ℝ first last)
    (hfirstSin : 0 < Real.sin (Real.sqrt curvature * firstRadius))
    (hlastSin : 0 < Real.sin (Real.sqrt curvature * lastRadius))
    (htime : time ∈ Icc (0 : ℝ) angle) :
    sphericalInterpolationHorizontal
        (modelPolarPoint curvature firstRadius first)
        (modelPolarPoint curvature lastRadius last) angle time ≠ 0 := by
  let firstCoefficient := Real.sin (angle - time) / Real.sin angle *
    Real.sin (Real.sqrt curvature * firstRadius)
  let lastCoefficient := Real.sin time / Real.sin angle *
    Real.sin (Real.sqrt curvature * lastRadius)
  have hsinAngle : 0 < Real.sin angle :=
    Real.sin_pos_of_pos_of_lt_pi hanglePositive hanglePi
  have hfirstCoefficient : 0 ≤ firstCoefficient := by
    dsimp only [firstCoefficient]
    exact mul_nonneg (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [htime.2]) (by linarith [htime.1, hanglePi])) hsinAngle.le)
      hfirstSin.le
  have hlastCoefficient : 0 ≤ lastCoefficient := by
    dsimp only [lastCoefficient]
    exact mul_nonneg (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      htime.1 (htime.2.trans hanglePi.le)) hsinAngle.le) hlastSin.le
  have hcoefficientSum : 0 < firstCoefficient + lastCoefficient := by
    rcases htime.1.eq_or_lt with rfl | htimePositive
    · dsimp only [firstCoefficient, lastCoefficient]
      simp only [sub_zero, div_self hsinAngle.ne', one_mul, Real.sin_zero,
        zero_div, zero_mul, add_zero]
      exact hfirstSin
    · have hlastPositive : 0 < lastCoefficient := by
        dsimp only [lastCoefficient]
        exact mul_pos (div_pos (Real.sin_pos_of_pos_of_lt_pi htimePositive
          (htime.2.trans_lt hanglePi)) hsinAngle) hlastSin
      linarith
  unfold sphericalInterpolationHorizontal
  simp only [modelPolarPoint_snd, smul_smul]
  change firstCoefficient • first + lastCoefficient • last ≠ 0
  intro hzero
  have hnorm := norm_add_sq_real
    (firstCoefficient • first) (lastCoefficient • last)
  rw [hzero, norm_zero, zero_pow (by norm_num), norm_smul, norm_smul,
    hfirstUnit, hlastUnit, mul_one, mul_one, real_inner_smul_left,
    real_inner_smul_right] at hnorm
  rw [Real.norm_eq_abs, abs_of_nonneg hfirstCoefficient,
    Real.norm_eq_abs, abs_of_nonneg hlastCoefficient] at hnorm
  rcases hfirstCoefficient.eq_or_lt with hfirstZero | hfirstPositive
  · rw [← hfirstZero] at hnorm hcoefficientSum
    nlinarith
  · rcases hlastCoefficient.eq_or_lt with hlastZero | hlastPositive
    · rw [← hlastZero] at hnorm hcoefficientSum
      nlinarith
    · have hinnerPositive : 0 < 1 + inner ℝ first last := by
        linarith
      have hstrict : 0 < 2 * firstCoefficient * lastCoefficient *
          (1 + inner ℝ first last) := by
        exact mul_pos
          (mul_pos (mul_pos (by norm_num) hfirstPositive) hlastPositive)
          hinnerPositive
      have hsquare : 0 ≤ (firstCoefficient - lastCoefficient) ^ 2 := sq_nonneg _
      nlinarith

theorem sphericalInterpolationHeight_lt_one_of_horizontal_ne_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first last : ModelPolarAmbient V) {angle time : ℝ}
    (hanglePositive : 0 < angle) (hanglePi : angle < Real.pi)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hinner : inner ℝ first last = Real.cos angle)
    (hhorizontal : sphericalInterpolationHorizontal first last angle time ≠ 0) :
    sphericalInterpolationHeight first last angle time < 1 := by
  have hnorm := sphericalInterpolation_norm first last hanglePositive hanglePi
    hfirstUnit hlastUnit hinner time
  have hproduct := WithLp.prod_norm_sq_eq_of_L2
    (sphericalInterpolation first last angle time)
  rw [hnorm, one_pow, sphericalInterpolation_fst, sphericalInterpolation_snd,
    Real.norm_eq_abs, sq_abs] at hproduct
  have hhorizontalNorm :
      0 < ‖sphericalInterpolationHorizontal first last angle time‖ :=
    norm_pos_iff.mpr hhorizontal
  nlinarith [sq_nonneg
    (sphericalInterpolationHeight first last angle time - 1)]

theorem modelPolarPoint_fst_pos
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature radius : ℝ} (hcurvature : 0 < curvature)
    (hradiusPositive : 0 < radius)
    (hradiusBound : radius < Real.pi / 2 / Real.sqrt curvature)
    (direction : V) :
    0 < (modelPolarPoint curvature radius direction).fst := by
  have hsqrtPositive : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hanglePositive : 0 < Real.sqrt curvature * radius :=
    mul_pos hsqrtPositive hradiusPositive
  have hangleBound : Real.sqrt curvature * radius < Real.pi / 2 := by
    have := (lt_div_iff₀ hsqrtPositive).mp hradiusBound
    nlinarith
  rw [modelPolarPoint_fst]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hangleBound⟩

theorem modelPolarPoint_sin_pos
    {curvature radius : ℝ} (hcurvature : 0 < curvature)
    (hradiusPositive : 0 < radius)
    (hradiusBound : radius < Real.pi / 2 / Real.sqrt curvature) :
    0 < Real.sin (Real.sqrt curvature * radius) := by
  have hsqrtPositive : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hanglePositive : 0 < Real.sqrt curvature * radius :=
    mul_pos hsqrtPositive hradiusPositive
  have hangleBound : Real.sqrt curvature * radius < Real.pi / 2 := by
    have := (lt_div_iff₀ hsqrtPositive).mp hradiusBound
    nlinarith
  exact Real.sin_pos_of_pos_of_lt_pi hanglePositive
    (hangleBound.trans (by linarith [Real.pi_pos]))

theorem modelHingeAngle_pos_of_ne
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature firstRadius lastRadius : ℝ) (first last : V)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hne : modelPolarPoint curvature firstRadius first ≠
      modelPolarPoint curvature lastRadius last) :
    0 < modelHingeAngle curvature firstRadius lastRadius first last := by
  unfold modelHingeAngle
  rw [Real.arccos_pos]
  exact (inner_lt_one_iff_real_of_norm_eq_one
    (modelPolarPoint_norm curvature firstRadius first hfirstUnit)
    (modelPolarPoint_norm curvature lastRadius last hlastUnit)).2 hne

theorem modelHingeAngle_lt_pi_of_fst_pos
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature firstRadius lastRadius : ℝ) (first last : V)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hfirstPositive : 0 < (modelPolarPoint curvature firstRadius first).fst)
    (hlastPositive : 0 < (modelPolarPoint curvature lastRadius last).fst) :
    modelHingeAngle curvature firstRadius lastRadius first last < Real.pi := by
  let firstPoint := modelPolarPoint curvature firstRadius first
  let lastPoint := modelPolarPoint curvature lastRadius last
  have hnotAntipodal : firstPoint ≠ -lastPoint := by
    intro heq
    have hfst := congrArg (fun point : ModelPolarAmbient V => point.fst) heq
    dsimp only [firstPoint, lastPoint] at hfst
    simp only [WithLp.neg_fst] at hfst
    nlinarith
  have hinnerNe : inner ℝ firstPoint lastPoint ≠ -1 := by
    exact fun hinner => hnotAntipodal
      ((inner_eq_neg_one_iff_of_norm_eq_one
        (modelPolarPoint_norm curvature firstRadius first hfirstUnit)
        (modelPolarPoint_norm curvature lastRadius last hlastUnit)).1 hinner)
  have hinnerLower : -1 ≤ inner ℝ firstPoint lastPoint :=
    neg_one_le_real_inner_of_norm_eq_one
      (modelPolarPoint_norm curvature firstRadius first hfirstUnit)
      (modelPolarPoint_norm curvature lastRadius last hlastUnit)
  unfold modelHingeAngle
  rw [Real.arccos_lt_pi]
  exact lt_of_le_of_ne hinnerLower hinnerNe.symm

set_option maxHeartbeats 6000000 in
theorem localWeakHingeDistanceInequality_of_northern
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [RegularSpace N] [SigmaCompactSpace N]
    [Nonempty N]
    [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : N) (first last : TangentSpace I p)
    (firstRadius lastRadius : ℝ)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hfirstRadiusPositive : 0 < firstRadius)
    (hlastRadiusPositive : 0 < lastRadius)
    (hfirstRadiusBound : firstRadius < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hlastRadiusBound : lastRadius < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hanglePositive : 0 < modelHingeAngle
      (pinchingConstant (I := I) hdim cov htor)
      firstRadius lastRadius first last)
    (hanglePi : modelHingeAngle
      (pinchingConstant (I := I) hdim cov htor)
      firstRadius lastRadius first last < Real.pi)
    (hheight : ∀ time ∈ Icc (0 : ℝ)
        (modelHingeAngle (pinchingConstant (I := I) hdim cov htor)
          firstRadius lastRadius first last),
      sphericalInterpolationHeight
          (modelPolarPoint (pinchingConstant (I := I) hdim cov htor)
            firstRadius first)
          (modelPolarPoint (pinchingConstant (I := I) hdim cov htor)
            lastRadius last)
          (modelHingeAngle (pinchingConstant (I := I) hdim cov htor)
            firstRadius lastRadius first last) time ∈ Ioo (0 : ℝ) 1) :
    dist
        (expMap (I := I) (M := N) p (firstRadius • first))
        (expMap (I := I) (M := N) p (lastRadius • last)) ≤
      modelHingeDistance (pinchingConstant (I := I) hdim cov htor)
        firstRadius lastRadius first last := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  let firstPoint := modelPolarPoint curvature firstRadius first
  let lastPoint := modelPolarPoint curvature lastRadius last
  let angle := modelHingeAngle curvature firstRadius lastRadius first last
  let interval := Icc (0 : ℝ) angle
  let radiusPath := sphericalInterpolationRadius curvature firstPoint lastPoint angle
  let directionPath := sphericalInterpolationDirection firstPoint lastPoint angle
  let radialRate : ℝ → ℝ := fun time => deriv radiusPath time
  let angularDirection : ℝ → TangentSpace I p := fun time => deriv directionPath time
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hcurvatureOne : 1 < curvature := by
    dsimp only [curvature]
    exact one_lt_pinchingConstant (I := I) hdim cov htor hpinch
  have hsqrtPositive : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hsqrtOne : 1 < Real.sqrt curvature := by
    nlinarith [Real.sq_sqrt hcurvature.le, Real.sqrt_nonneg curvature]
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
  have hfirstRadiusWindow : firstRadius < Real.pi / Real.sqrt curvature := by
    exact hfirstRadiusBound.trans
      ((div_lt_div_iff_of_pos_right hsqrtPositive).2 (by linarith [Real.pi_pos]))
  have hlastRadiusWindow : lastRadius < Real.pi / Real.sqrt curvature := by
    exact hlastRadiusBound.trans
      ((div_lt_div_iff_of_pos_right hsqrtPositive).2 (by linarith [Real.pi_pos]))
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
    sphericalInterpolationDirection_contDiffOn firstPoint lastPoint angle interval
      hhorizontalNonzero
  have hliftSmooth : CMDiff[interval] 1
      (fun time => expMap (I := I) (M := N) p
        (radiusPath time • directionPath time)) := by
    have htangentContDiff : ContDiffOn ℝ 1
        (fun time => radiusPath time • directionPath time) interval := by
      exact hradiusContDiff.smul hdirectionContDiff
    have hexponential : ContMDiff 𝓘(ℝ, TangentSpace I p) I 1
        (fun tangent => expMap (I := I) (M := N) p tangent) :=
      (expMapFiber_contMDiff_two (I := I) (M := N) p).of_le (by norm_num)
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
  have hradiusNorth : ∀ time ∈ interval,
      radiusPath time < Real.pi / 2 / Real.sqrt curvature := by
    intro time htime
    change modelPolarRadius curvature
      (sphericalInterpolation firstPoint lastPoint angle time) < _
    exact modelPolarRadius_lt_pi_div_two_div_sqrt hcurvature _
      (hheight time htime).1
  have hradiusHalfPi : ∀ time ∈ interval, radiusPath time < Real.pi / 2 := by
    intro time htime
    exact (hradiusNorth time htime).trans (div_lt_self (by positivity) hsqrtOne)
  have hradiusWindow : ∀ time ∈ interval,
      radiusPath time < Real.pi / Real.sqrt curvature := by
    intro time htime
    exact (hradiusNorth time htime).trans
      ((div_lt_div_iff_of_pos_right hsqrtPositive).2 (by linarith [Real.pi_pos]))
  have hmodelLength :
      ∫⁻ time in interval,
          ENNReal.ofReal (Real.sqrt ((radialRate time) ^ 2 +
            (sn curvature (radiusPath time) * ‖angularDirection time‖) ^ 2)) ≤
        ENNReal.ofReal (modelHingeDistance curvature firstRadius lastRadius
          first last) := by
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
  have hcomparison := riemannianEDist_expMap_polarPath_le_modelLength
    (I := I) (M := N) hdim cov htor hmet hpinch p radiusPath radialRate
      directionPath angularDirection (ENNReal.ofReal
        (modelHingeDistance curvature firstRadius lastRadius first last))
      hanglePositive.le hliftSmooth hradiusDerivative hdirectionDerivative
      hdirectionUnit horthogonal hradiusPositive hradiusHalfPi hradiusWindow
      hmodelLength
  rw [hradiusFirst, hradiusLast, hdirectionFirst, hdirectionLast] at hcomparison
  have hconverted : ENNReal.ofReal
      (dist (expMap (I := I) (M := N) p (firstRadius • first))
        (expMap (I := I) (M := N) p (lastRadius • last))) ≤
      ENNReal.ofReal (modelHingeDistance curvature firstRadius lastRadius
        first last) := by
    simpa only [← IsRiemannianManifold.out, edist_dist] using hcomparison
  exact (ENNReal.ofReal_le_ofReal_iff
    (modelHingeDistance_nonneg curvature firstRadius lastRadius first last)).mp
      hconverted

set_option maxHeartbeats 6000000 in
theorem localWeakHingeDistanceInequality_of_nonantipodal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [RegularSpace N] [SigmaCompactSpace N]
    [Nonempty N]
    [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : N) (first last : TangentSpace I p)
    (firstRadius lastRadius : ℝ)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hfirstRadiusPositive : 0 < firstRadius)
    (hlastRadiusPositive : 0 < lastRadius)
    (hfirstRadiusBound : firstRadius < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hlastRadiusBound : lastRadius < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hmodelPointsNe :
      modelPolarPoint (pinchingConstant (I := I) hdim cov htor)
          firstRadius first ≠
        modelPolarPoint (pinchingConstant (I := I) hdim cov htor)
          lastRadius last)
    (hdirectionsNotAntipodal : first ≠ -last) :
    dist
        (expMap (I := I) (M := N) p (firstRadius • first))
        (expMap (I := I) (M := N) p (lastRadius • last)) ≤
      modelHingeDistance (pinchingConstant (I := I) hdim cov htor)
        firstRadius lastRadius first last := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  let firstPoint := modelPolarPoint curvature firstRadius first
  let lastPoint := modelPolarPoint curvature lastRadius last
  let angle := modelHingeAngle curvature firstRadius lastRadius first last
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hfirstPointNorm : ‖firstPoint‖ = 1 :=
    modelPolarPoint_norm curvature firstRadius first hfirstUnit
  have hlastPointNorm : ‖lastPoint‖ = 1 :=
    modelPolarPoint_norm curvature lastRadius last hlastUnit
  have hfirstHeight : 0 < firstPoint.fst :=
    modelPolarPoint_fst_pos hcurvature hfirstRadiusPositive hfirstRadiusBound first
  have hlastHeight : 0 < lastPoint.fst :=
    modelPolarPoint_fst_pos hcurvature hlastRadiusPositive hlastRadiusBound last
  have hanglePositive : 0 < angle := by
    exact modelHingeAngle_pos_of_ne curvature firstRadius lastRadius first last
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
    modelPolarPoint_sin_pos hcurvature hfirstRadiusPositive hfirstRadiusBound
  have hlastSin : 0 < Real.sin (Real.sqrt curvature * lastRadius) :=
    modelPolarPoint_sin_pos hcurvature hlastRadiusPositive hlastRadiusBound
  have hinner : inner ℝ firstPoint lastPoint = Real.cos angle := by
    symm
    exact cos_modelHingeAngle curvature firstRadius lastRadius first last
      hfirstUnit hlastUnit
  have hheight : ∀ time ∈ Icc (0 : ℝ) angle,
      sphericalInterpolationHeight firstPoint lastPoint angle time ∈ Ioo (0 : ℝ) 1 := by
    intro time htime
    have hhorizontal :
        sphericalInterpolationHorizontal firstPoint lastPoint angle time ≠ 0 :=
      sphericalInterpolationHorizontal_ne_zero_of_inner_gt_neg_one
        curvature firstRadius lastRadius first last hanglePositive hanglePi
          hfirstUnit hlastUnit hdirectionInner hfirstSin hlastSin htime
    exact ⟨sphericalInterpolationHeight_pos firstPoint lastPoint hanglePositive
      hanglePi hfirstHeight hlastHeight htime,
      sphericalInterpolationHeight_lt_one_of_horizontal_ne_zero firstPoint lastPoint
        hanglePositive hanglePi hfirstPointNorm hlastPointNorm hinner hhorizontal⟩
  exact localWeakHingeDistanceInequality_of_northern hdim cov htor hmet hpinch p
    first last firstRadius lastRadius hfirstUnit hlastUnit hfirstRadiusPositive
    hlastRadiusPositive hfirstRadiusBound hlastRadiusBound hanglePositive hanglePi
    hheight

theorem exists_unit_orthogonal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    (hdim : 2 ≤ Module.finrank ℝ E) (p : N)
    (direction : TangentSpace I p) (hdirection : ‖direction‖ = 1) :
    ∃ orthogonal : TangentSpace I p,
      ‖orthogonal‖ = 1 ∧ inner ℝ orthogonal direction = 0 := by
  letI : FiniteDimensional ℝ (TangentSpace I p) := by
    change FiniteDimensional ℝ E
    infer_instance
  have hdimTangent : 2 ≤ Module.finrank ℝ (TangentSpace I p) := by
    change 2 ≤ Module.finrank ℝ E
    exact hdim
  have hdirectionNe : direction ≠ 0 := by
    intro h
    rw [h, norm_zero] at hdirection
    norm_num at hdirection
  have hspanNeTop : ℝ ∙ direction ≠ (⊤ : Submodule ℝ (TangentSpace I p)) := by
    intro htop
    have hfinrankEq := congrArg
      (fun subspace : Submodule ℝ (TangentSpace I p) => Module.finrank ℝ subspace)
      htop
    have hfinrank : Module.finrank ℝ (TangentSpace I p) = 1 := by
      simpa [finrank_span_singleton hdirectionNe] using hfinrankEq.symm
    omega
  obtain ⟨vector, _, hvector⟩ :=
    SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hspanNeTop)
  let orthogonalPart := vector - (inner ℝ vector direction) • direction
  have horthogonalPart : inner ℝ orthogonalPart direction = 0 := by
    dsimp only [orthogonalPart]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hdirection]
    simp
  have horthogonalPartNe : orthogonalPart ≠ 0 := by
    intro hzero
    apply hvector
    have hvectorEq : vector = (inner ℝ vector direction) • direction := by
      dsimp only [orthogonalPart] at hzero
      exact sub_eq_zero.mp hzero
    rw [hvectorEq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton direction))
  let orthogonal := NormedSpace.normalize orthogonalPart
  refine ⟨orthogonal, NormedSpace.norm_normalize horthogonalPartNe, ?_⟩
  dsimp only [orthogonal, NormedSpace.normalize]
  rw [real_inner_smul_left, horthogonalPart, mul_zero]

theorem unit_eq_or_eq_neg_of_finrank_two
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = 2)]
    {tangent first second : V}
    (htangent : tangent ≠ 0)
    (hfirstNorm : ‖first‖ = 1)
    (hsecondNorm : ‖second‖ = 1)
    (hfirstOrthogonal : inner ℝ tangent first = 0)
    (hsecondOrthogonal : inner ℝ tangent second = 0) :
    first = second ∨ first = -second := by
  have hfirstNe : first ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hfirstNorm
    norm_num at hfirstNorm
  have hsecondSpan : second ∈ ℝ ∙ first :=
    Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
      htangent hfirstNe hsecondOrthogonal hfirstOrthogonal
  rw [Submodule.mem_span_singleton] at hsecondSpan
  obtain ⟨coefficient, hcoefficient⟩ := hsecondSpan
  have habs : |coefficient| = 1 := by
    have hnorm := congrArg norm hcoefficient
    simpa [norm_smul, hfirstNorm, hsecondNorm] using hnorm
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp
      (by simpa using habs) with hcoefficientOne | hcoefficientNeg
  · left
    rw [← hcoefficient, hcoefficientOne, one_smul]
  · right
    rw [← hcoefficient, hcoefficientNeg]
    simp

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem tangent_transport_eq_of_total_eq
    {p q : M} {first : TangentSpace I p} {second : TangentSpace I q}
    (htotal : (⟨p, first⟩ : TangentBundle I M) = ⟨q, second⟩)
    (hbase : p = q) :
    hbase ▸ first = second := by
  cases htotal
  have hbaseRfl : hbase = rfl := Subsingleton.elim _ _
  rw [hbaseRfl]

theorem exists_unitNormalParallelField_geodesic
    (hdim : 2 ≤ Module.finrank ℝ E) (p : M)
    (velocity : TangentSpace I p) (hvelocity : ‖velocity‖ = 1) :
    ∃ parallel : FieldAlong (I := I)
        (geodesic (I := I) (M := M) p velocity),
      IsParallelAlong (I := I) (M := M)
        (geodesic (I := I) (M := M) p velocity) parallel ∧
      (∀ time, inner ℝ (parallel time) (parallel time) = 1) ∧
      ∀ time, inner ℝ (parallel time)
        (curveVelocity (I := I)
          (geodesic (I := I) (M := M) p velocity) time) = 0 := by
  let curve := geodesic (I := I) (M := M) p velocity
  have hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) p velocity
  have hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time :=
    geodesic_curveCoordinate_contDiffAt_two (I := I) (M := M) p velocity
  have hvelocityParallel : IsParallelAlong (I := I) (M := M) curve
      (curveVelocity (I := I) curve) :=
    geodesic_curveVelocity_isParallelAlong (I := I) (M := M) p velocity
  have hvelocityZero : ‖curveVelocity (I := I) curve 0‖ = 1 := by
    rw [show ‖curveVelocity (I := I) curve 0‖ = ‖velocity‖ by
      exact geodesic_curveVelocity_norm_eq_initial
        (I := I) (M := M) p velocity 0, hvelocity]
  obtain ⟨orthogonal, horthogonalUnit, horthogonal⟩ :=
    exists_unit_orthogonal (I := I) hdim (curve 0)
      (curveVelocity (I := I) curve 0) hvelocityZero
  have hfinrank : 0 < Module.finrank ℝ E := by omega
  let parallel := parallelTransportField
    (I := I) (M := M) curve 0 hcurve hfinrank hposition orthogonal
  have hparallel : IsParallelAlong (I := I) (M := M) curve parallel :=
    parallelTransportField_isParallelAlong
      (I := I) (M := M) curve 0 hcurve hfinrank hposition orthogonal
  let velocityTransport := parallelTransportField
    (I := I) (M := M) curve 0 hcurve hfinrank hposition
      (curveVelocity (I := I) curve 0)
  have hvelocityTransportParallel : IsParallelAlong (I := I) (M := M) curve
      velocityTransport :=
    parallelTransportField_isParallelAlong
      (I := I) (M := M) curve 0 hcurve hfinrank hposition
        (curveVelocity (I := I) curve 0)
  have hvelocityTransport : velocityTransport = curveVelocity (I := I) curve := by
    apply parallelFieldAlong_unique
      (I := I) (M := M) curve 0 hcurve hfinrank hposition
        velocityTransport (curveVelocity (I := I) curve)
          hvelocityTransportParallel hvelocityParallel
    simp only [velocityTransport, parallelTransportField_source]
  refine ⟨parallel, hparallel, ?_, ?_⟩
  · intro time
    change inner ℝ
      (parallelTransport (I := I) (M := M) curve 0 time hcurve hfinrank hposition
        orthogonal)
      (parallelTransport (I := I) (M := M) curve 0 time hcurve hfinrank hposition
        orthogonal) = 1
    rw [parallelTransport_inner, real_inner_self_eq_norm_sq, horthogonalUnit]
    norm_num
  · intro time
    rw [← congrFun hvelocityTransport time]
    change inner ℝ
      (parallelTransport (I := I) (M := M) curve 0 time hcurve hfinrank hposition
        orthogonal)
      (parallelTransport (I := I) (M := M) curve 0 time hcurve hfinrank hposition
        (curveVelocity (I := I) curve 0)) = 0
    rw [parallelTransport_inner, horthogonal]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [CompactSpace M]
  [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)] in
theorem parallelUnitNormal_endpoint_eq_or_eq_neg_of_finrank_two
    (hdim : Module.finrank ℝ E = 2)
    (curve : ℝ → M) (parallel : FieldAlong (I := I) curve) (period : ℝ)
    (hcurvePeriodic : curve period = curve 0)
    (hvelocityPeriodic :
      hcurvePeriodic ▸ curveVelocity (I := I) curve period =
        curveVelocity (I := I) curve 0)
    (hvelocityUnit : ‖curveVelocity (I := I) curve 0‖ = 1)
    (hparallelUnit : ∀ time, inner ℝ (parallel time) (parallel time) = 1)
    (hnormal : ∀ time,
      inner ℝ (parallel time) (curveVelocity (I := I) curve time) = 0) :
    hcurvePeriodic ▸ parallel period = parallel 0 ∨
      hcurvePeriodic ▸ parallel period = -parallel 0 := by
  let transportedPeriod := hcurvePeriodic ▸ parallel period
  have transport_norm (p q : M) (h : p = q)
      (vector : TangentSpace I p) :
      ‖h ▸ vector‖ = ‖vector‖ := by
    cases h
    rfl
  have transport_inner (p q : M) (h : p = q)
      (first second : TangentSpace I p) :
      inner ℝ (h ▸ first) (h ▸ second) = inner ℝ first second := by
    cases h
    rfl
  haveI : Fact (Module.finrank ℝ (TangentSpace I (curve 0)) = 2) := by
    constructor
    change Module.finrank ℝ E = 2
    exact hdim
  have hvelocityNe : curveVelocity (I := I) curve 0 ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hvelocityUnit
    norm_num at hvelocityUnit
  have hparallelZeroNorm : ‖parallel 0‖ = 1 := by
    have hinner := hparallelUnit 0
    rw [real_inner_self_eq_norm_sq] at hinner
    nlinarith [norm_nonneg (parallel 0)]
  have hparallelPeriodOriginalNorm : ‖parallel period‖ = 1 := by
    have hinner := hparallelUnit period
    rw [real_inner_self_eq_norm_sq] at hinner
    nlinarith [norm_nonneg (parallel period)]
  have hparallelPeriodNorm : ‖transportedPeriod‖ = 1 := by
    change ‖hcurvePeriodic ▸ parallel period‖ = 1
    rw [transport_norm]
    exact hparallelPeriodOriginalNorm
  have hzeroOrthogonal :
      inner ℝ (curveVelocity (I := I) curve 0) (parallel 0) = 0 := by
    rw [real_inner_comm]
    exact hnormal 0
  have hperiodOrthogonal :
      inner ℝ (curveVelocity (I := I) curve 0) transportedPeriod = 0 := by
    calc
      inner ℝ (curveVelocity (I := I) curve 0) transportedPeriod =
          inner ℝ (hcurvePeriodic ▸ curveVelocity (I := I) curve period)
            (hcurvePeriodic ▸ parallel period) := by
            rw [hvelocityPeriodic]
      _ = inner ℝ (curveVelocity (I := I) curve period)
          (parallel period) :=
        transport_inner (curve period) (curve 0) hcurvePeriodic
          (curveVelocity (I := I) curve period) (parallel period)
      _ = 0 := by
        rw [real_inner_comm]
        exact hnormal period
  rcases unit_eq_or_eq_neg_of_finrank_two hvelocityNe
      hparallelZeroNorm hparallelPeriodNorm hzeroOrthogonal
      hperiodOrthogonal with hsame | hopposite
  · left
    exact hsame.symm
  · right
    have hneg := congrArg Neg.neg hopposite
    simpa using hneg.symm

theorem dist_expMap_unit_smul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N]
    [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (p : N) (direction : TangentSpace I p) (hdirection : ‖direction‖ = 1)
    {radius : ℝ} (hradius : 0 ≤ radius) :
    dist p (expMap (I := I) (M := N) p (radius • direction)) ≤ radius := by
  let curve := geodesic (I := I) (M := N) p direction
  have hcurveSmooth : ContMDiff 𝓘(ℝ, ℝ) I 1 curve := by
    intro time
    rw [contMDiffAt_iff_target]
    refine ⟨(geodesic_continuous
      (I := I) (M := N) p direction).continuousAt, ?_⟩
    exact (geodesic_curveCoordinate_contDiffAt_two
      (I := I) (M := N) p direction time).contMDiffAt.of_le (by norm_num)
  have hlength := Manifold.riemannianEDist_le_pathELength
    (I := I) (x := p) (y := curve radius) hcurveSmooth.contMDiffOn
      (by simp only [curve, geodesic, globalGeodesicOrbit_initial]) rfl hradius
  have hintegral :
      (∫⁻ current in Icc (0 : ℝ) radius,
        ‖mfderiv 𝓘(ℝ, ℝ) I curve current 1‖ₑ) = ENNReal.ofReal radius := by
    calc
      (∫⁻ current in Icc (0 : ℝ) radius,
          ‖mfderiv 𝓘(ℝ, ℝ) I curve current 1‖ₑ) =
          (∫⁻ _current in Icc (0 : ℝ) radius, (1 : ENNReal)) := by
        apply setLIntegral_congr_fun measurableSet_Icc
        intro current _
        change ‖mfderiv 𝓘(ℝ, ℝ) I
          (geodesic (I := I) (M := N) p direction) current 1‖ₑ = (1 : ENNReal)
        rw [← ofReal_norm,
          mfderiv_geodesic_apply_one_eq_curveVelocity
            (I := I) (M := N) p direction current,
          geodesic_curveVelocity_norm_eq_initial
            (I := I) (M := N) p direction current,
          hdirection]
        norm_num
      _ = ENNReal.ofReal radius := by simp
  rw [← IsRiemannianManifold.out, edist_dist,
    Manifold.pathELength_eq_lintegral_mfderiv_Icc, hintegral] at hlength
  change ENNReal.ofReal
    (dist p (geodesic (I := I) (M := N) p direction radius)) ≤
      ENNReal.ofReal radius at hlength
  rw [← expMap_smul] at hlength
  exact (ENNReal.ofReal_le_ofReal_iff hradius).mp hlength

set_option maxHeartbeats 3000000 in
theorem dist_expMap_unit_smul_eq_of_lt_localRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (p : N) (direction : TangentSpace I p) (hdirection : ‖direction‖ = 1) :
    ∃ radius > (0 : ℝ), ∀ time ∈ Ioo (0 : ℝ) radius,
      dist p (expMap (I := I) (M := N) p (time • direction)) = time := by
  let package := Classical.choice
    (Submission.NormalNeighborhood.exp_local_equiv_two I N p)
  obtain ⟨radius, hradius, hsource⟩ :=
    localExpMap_source_contains_ball (I := I) (M := N) package
  refine ⟨radius, hradius, ?_⟩
  intro time htime
  let tangent := time • direction
  have htangentNorm : ‖tangent‖ = time := by
    dsimp only [tangent]
    rw [norm_smul, hdirection, mul_one, Real.norm_eq_abs, abs_of_pos htime.1]
  have htangentBall : tangent ∈ Metric.ball (0 : TangentSpace I p) radius := by
    rw [Metric.mem_ball, dist_zero_right, htangentNorm]
    exact htime.2
  have htangentSource := hsource htangentBall
  have hendpointNe : expMap (I := I) (M := N) p tangent ≠ p := by
    intro hendpoint
    have hzeroSource := zero_mem_localExpMap_source (I := I) (M := N) package
    have heq : expMap (I := I) (M := N) p tangent =
        expMap (I := I) (M := N) p 0 := by
      rw [expMap_zero]
      exact hendpoint
    have htangentZero := expMap_injectiveOn_localExpMap_source
      (I := I) (M := N) package htangentSource hzeroSource heq
    have : ‖tangent‖ = 0 := by rw [htangentZero, norm_zero]
    rw [htangentNorm] at this
    exact (ne_of_gt htime.1) this
  obtain ⟨minimizer, hminimizerNorm, hminimizerEndpoint⟩ :=
    exists_minimizing_expMap_vector (I := I) p
      (expMap (I := I) (M := N) p tangent) hendpointNe.symm
  have hdistanceLe : dist p (expMap (I := I) (M := N) p tangent) ≤ time := by
    dsimp only [tangent]
    exact dist_expMap_unit_smul_le p direction hdirection htime.1.le
  have hminimizerBall : minimizer ∈ Metric.ball (0 : TangentSpace I p) radius := by
    rw [Metric.mem_ball, dist_zero_right, hminimizerNorm]
    exact hdistanceLe.trans_lt htime.2
  have hminimizerSource := hsource hminimizerBall
  have hminimizerEq : minimizer = tangent := by
    apply expMap_injectiveOn_localExpMap_source
      (I := I) (M := N) package hminimizerSource htangentSource
    rw [hminimizerEndpoint]
  rw [← hminimizerNorm, hminimizerEq, htangentNorm]

theorem dist_expMap_same_direction_le_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N]
    [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (p : N) (direction : TangentSpace I p) (hdirection : ‖direction‖ = 1)
    {firstRadius lastRadius : ℝ} (hradii : firstRadius ≤ lastRadius) :
    dist (expMap (I := I) (M := N) p (firstRadius • direction))
      (expMap (I := I) (M := N) p (lastRadius • direction)) ≤
        lastRadius - firstRadius := by
  let initial : TangentBundle I N := ⟨p, direction⟩
  let state := globalGeodesicOrbit (I := I) (M := N) initial firstRadius
  have hstateNorm : ‖state.2‖ = 1 := by
    exact (globalGeodesicOrbit_snd_norm_eq_initial
      (I := I) (M := N) initial firstRadius).trans hdirection
  have hbound := dist_expMap_unit_smul_le
    (I := I) (N := N) state.1 state.2 hstateNorm (sub_nonneg.mpr hradii)
  have hsource : state.1 = expMap (I := I) (M := N) p
      (firstRadius • direction) := by
    rw [expMap_smul]
    rfl
  have htarget : expMap (I := I) (M := N) state.1
      ((lastRadius - firstRadius) • state.2) =
        expMap (I := I) (M := N) p (lastRadius • direction) := by
    rw [expMap_smul, expMap_smul]
    change (globalGeodesicOrbit (I := I) (M := N) state
      (lastRadius - firstRadius)).1 =
      (globalGeodesicOrbit (I := I) (M := N) initial lastRadius).1
    rw [globalGeodesicOrbit_add]
    congr 2
    ring
  change dist state.1
    (expMap (I := I) (M := N) state.1
      ((lastRadius - firstRadius) • state.2)) ≤ lastRadius - firstRadius at hbound
  rw [htarget, hsource] at hbound
  exact hbound

theorem dist_expMap_same_direction_le_abs_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N]
    [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (p : N) (direction : TangentSpace I p) (hdirection : ‖direction‖ = 1)
    (firstRadius lastRadius : ℝ) :
    dist (expMap (I := I) (M := N) p (firstRadius • direction))
      (expMap (I := I) (M := N) p (lastRadius • direction)) ≤
        |lastRadius - firstRadius| := by
  rcases le_total firstRadius lastRadius with hradii | hradii
  · rw [abs_of_nonneg (sub_nonneg.mpr hradii)]
    exact dist_expMap_same_direction_le_sub p direction hdirection hradii
  · rw [abs_of_nonpos (sub_nonpos.mpr hradii), neg_sub, dist_comm]
    exact dist_expMap_same_direction_le_sub p direction hdirection hradii

theorem modelHingeDistance_antipodal
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature firstRadius lastRadius : ℝ} (first : V)
    (hcurvature : 0 < curvature) (hfirstUnit : ‖first‖ = 1)
    (hfirstRadius : 0 ≤ firstRadius) (hlastRadius : 0 ≤ lastRadius)
    (hsumBound : firstRadius + lastRadius ≤ Real.pi / Real.sqrt curvature) :
    modelHingeDistance curvature firstRadius lastRadius first (-first) =
      firstRadius + lastRadius := by
  have hsqrtPositive : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hangleNonnegative :
      0 ≤ Real.sqrt curvature * (firstRadius + lastRadius) :=
    mul_nonneg hsqrtPositive.le (add_nonneg hfirstRadius hlastRadius)
  have hangleBound :
      Real.sqrt curvature * (firstRadius + lastRadius) ≤ Real.pi := by
    have := (le_div_iff₀ hsqrtPositive).mp hsumBound
    nlinarith
  have hinner : inner ℝ first (-first) = -1 := by
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hfirstUnit]
    norm_num
  unfold modelHingeDistance modelHingeAngle
  rw [modelPolarPoint_inner, hinner]
  have hcos :
      Real.cos (Real.sqrt curvature * firstRadius) *
          Real.cos (Real.sqrt curvature * lastRadius) +
        Real.sin (Real.sqrt curvature * firstRadius) *
          Real.sin (Real.sqrt curvature * lastRadius) * -1 =
        Real.cos (Real.sqrt curvature * (firstRadius + lastRadius)) := by
    calc
      _ = Real.cos (Real.sqrt curvature * firstRadius +
          Real.sqrt curvature * lastRadius) := by
        rw [Real.cos_add]
        ring
      _ = _ := by congr 1; ring
  rw [hcos, Real.arccos_cos hangleNonnegative hangleBound]
  field_simp

theorem modelHingeDistance_same
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature firstRadius lastRadius : ℝ} (first : V)
    (hcurvature : 0 < curvature) (hfirstUnit : ‖first‖ = 1)
    (hfirstRadius : 0 ≤ firstRadius) (hlastRadius : 0 ≤ lastRadius)
    (hfirstBound : firstRadius ≤ Real.pi / Real.sqrt curvature)
    (hlastBound : lastRadius ≤ Real.pi / Real.sqrt curvature) :
    modelHingeDistance curvature firstRadius lastRadius first first =
      |lastRadius - firstRadius| := by
  have hsqrtPositive : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hdiffBound : |lastRadius - firstRadius| ≤ Real.pi / Real.sqrt curvature := by
    rw [abs_le]
    constructor <;> linarith
  have hangleNonnegative :
      0 ≤ Real.sqrt curvature * |lastRadius - firstRadius| :=
    mul_nonneg hsqrtPositive.le (abs_nonneg _)
  have hangleBound :
      Real.sqrt curvature * |lastRadius - firstRadius| ≤ Real.pi := by
    simpa only [mul_comm] using (le_div_iff₀ hsqrtPositive).mp hdiffBound
  have hinner : inner ℝ first first = 1 := by
    rw [real_inner_self_eq_norm_sq, hfirstUnit]
    norm_num
  unfold modelHingeDistance modelHingeAngle
  rw [modelPolarPoint_inner, hinner, mul_one]
  have hcos :
      Real.cos (Real.sqrt curvature * firstRadius) *
          Real.cos (Real.sqrt curvature * lastRadius) +
        Real.sin (Real.sqrt curvature * firstRadius) *
          Real.sin (Real.sqrt curvature * lastRadius) =
        Real.cos (Real.sqrt curvature * |lastRadius - firstRadius|) := by
    have habs : Real.sqrt curvature * |lastRadius - firstRadius| =
        |Real.sqrt curvature * (lastRadius - firstRadius)| := by
      rw [abs_mul, abs_of_nonneg hsqrtPositive.le]
    rw [habs, Real.cos_abs]
    calc
      _ = Real.cos (Real.sqrt curvature * lastRadius -
          Real.sqrt curvature * firstRadius) := by
        rw [Real.cos_sub]
        ring
      _ = _ := by congr 1; ring
  rw [hcos, Real.arccos_cos hangleNonnegative hangleBound]
  field_simp

theorem modelPolarPoint_eq_of_northern
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature firstRadius lastRadius : ℝ} {first last : V}
    (hcurvature : 0 < curvature)
    (hfirstRadiusPositive : 0 < firstRadius)
    (hlastRadiusPositive : 0 < lastRadius)
    (hfirstRadiusBound : firstRadius < Real.pi / 2 / Real.sqrt curvature)
    (hlastRadiusBound : lastRadius < Real.pi / 2 / Real.sqrt curvature)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hpoints : modelPolarPoint curvature firstRadius first =
      modelPolarPoint curvature lastRadius last) :
    firstRadius = lastRadius ∧ first = last := by
  have hsqrtPositive : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hhalfPi : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hfirstWindow : firstRadius < Real.pi / Real.sqrt curvature :=
    hfirstRadiusBound.trans ((div_lt_div_iff_of_pos_right hsqrtPositive).2 hhalfPi)
  have hlastWindow : lastRadius < Real.pi / Real.sqrt curvature :=
    hlastRadiusBound.trans ((div_lt_div_iff_of_pos_right hsqrtPositive).2 hhalfPi)
  constructor
  · have hradius := congrArg (modelPolarRadius curvature) hpoints
    rw [modelPolarRadius_modelPolarPoint hcurvature hfirstRadiusPositive.le
      hfirstWindow.le first,
      modelPolarRadius_modelPolarPoint hcurvature hlastRadiusPositive.le
        hlastWindow.le last] at hradius
    exact hradius
  · have hdirection := congrArg modelPolarDirection hpoints
    rw [modelPolarDirection_modelPolarPoint hcurvature hfirstRadiusPositive
      hfirstWindow first hfirstUnit,
      modelPolarDirection_modelPolarPoint hcurvature hlastRadiusPositive
        hlastWindow last hlastUnit] at hdirection
    exact hdirection

set_option maxHeartbeats 6000000 in
theorem localWeakHingeDistanceInequality
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [RegularSpace N] [SigmaCompactSpace N]
    [Nonempty N]
    [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : N) (first last : TangentSpace I p)
    (firstRadius lastRadius : ℝ)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hfirstRadiusPositive : 0 < firstRadius)
    (hlastRadiusPositive : 0 < lastRadius)
    (hfirstRadiusBound : firstRadius < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hlastRadiusBound : lastRadius < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor)) :
    dist
        (expMap (I := I) (M := N) p (firstRadius • first))
        (expMap (I := I) (M := N) p (lastRadius • last)) ≤
      modelHingeDistance (pinchingConstant (I := I) hdim cov htor)
        firstRadius lastRadius first last := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  change firstRadius < Real.pi / 2 / Real.sqrt curvature at hfirstRadiusBound
  change lastRadius < Real.pi / 2 / Real.sqrt curvature at hlastRadiusBound
  by_cases hmodelPoints : modelPolarPoint curvature firstRadius first =
      modelPolarPoint curvature lastRadius last
  · have hequal := modelPolarPoint_eq_of_northern hcurvature
      hfirstRadiusPositive hlastRadiusPositive hfirstRadiusBound hlastRadiusBound
        hfirstUnit hlastUnit hmodelPoints
    rw [hequal.1, hequal.2]
    simpa only [dist_self] using
      modelHingeDistance_nonneg curvature lastRadius lastRadius last last
  · by_cases hantipodal : first = -last
    · have hlast : last = -first := by
        simpa using (congrArg Neg.neg hantipodal).symm
      subst last
      have hfirstRadial := dist_expMap_unit_smul_le p first hfirstUnit
        hfirstRadiusPositive.le
      have hlastRadial := dist_expMap_unit_smul_le p (-first)
        (by simpa) hlastRadiusPositive.le
      have hsumBound :
          firstRadius + lastRadius ≤ Real.pi / Real.sqrt curvature := by
        calc
          firstRadius + lastRadius ≤
              2 * (Real.pi / 2 / Real.sqrt curvature) := by
            linarith [hfirstRadiusBound, hlastRadiusBound]
          _ = Real.pi / Real.sqrt curvature := by ring
      calc
        dist (expMap (I := I) (M := N) p (firstRadius • first))
            (expMap (I := I) (M := N) p (lastRadius • -first)) ≤
            dist (expMap (I := I) (M := N) p (firstRadius • first)) p +
              dist p (expMap (I := I) (M := N) p (lastRadius • -first)) :=
          dist_triangle _ p _
        _ ≤ firstRadius + lastRadius := by
          exact add_le_add (by simpa only [dist_comm] using hfirstRadial) hlastRadial
        _ = modelHingeDistance curvature firstRadius lastRadius first (-first) :=
          (modelHingeDistance_antipodal first hcurvature hfirstUnit
            hfirstRadiusPositive.le hlastRadiusPositive.le hsumBound).symm
    · exact localWeakHingeDistanceInequality_of_nonantipodal hdim cov htor
        hmet hpinch p first last firstRadius lastRadius hfirstUnit hlastUnit
          hfirstRadiusPositive hlastRadiusPositive hfirstRadiusBound hlastRadiusBound
          hmodelPoints hantipodal


set_option maxHeartbeats 6000000 in
theorem localStrictHingeDistanceInequality_of_northern
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [RegularSpace N] [SigmaCompactSpace N]
    [Nonempty N]
    [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : N) (first last : TangentSpace I p)
    (firstRadius lastRadius : ℝ)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hlinear : LinearIndependent ℝ ![first, last])
    (hfirstRadiusPositive : 0 < firstRadius)
    (hlastRadiusPositive : 0 < lastRadius)
    (hfirstRadiusBound : firstRadius < Real.pi / 2)
    (hlastRadiusBound : lastRadius < Real.pi / 2)
    (hanglePositive : 0 < modelHingeAngle 1 firstRadius lastRadius first last)
    (hanglePi : modelHingeAngle 1 firstRadius lastRadius first last < Real.pi)
    (hheight : ∀ time ∈ Icc (0 : ℝ)
        (modelHingeAngle 1 firstRadius lastRadius first last),
      sphericalInterpolationHeight
          (modelPolarPoint 1 firstRadius first)
          (modelPolarPoint 1 lastRadius last)
          (modelHingeAngle 1 firstRadius lastRadius first last) time ∈ Ioo (0 : ℝ) 1) :
    dist
        (expMap (I := I) (M := N) p (firstRadius • first))
        (expMap (I := I) (M := N) p (lastRadius • last)) <
      modelHingeDistance 1 firstRadius lastRadius first last := by
  let curvature := (1 : ℝ)
  let lowerCurvature := pinchingConstant (I := I) hdim cov htor
  let firstPoint := modelPolarPoint curvature firstRadius first
  let lastPoint := modelPolarPoint curvature lastRadius last
  let angle := modelHingeAngle curvature firstRadius lastRadius first last
  let interval := Icc (0 : ℝ) angle
  let radiusPath := sphericalInterpolationRadius curvature firstPoint lastPoint angle
  let directionPath := sphericalInterpolationDirection firstPoint lastPoint angle
  let radialRate : ℝ → ℝ := fun time => deriv radiusPath time
  let angularDirection : ℝ → TangentSpace I p := fun time => deriv directionPath time
  have hcurvature : 0 < curvature := by simp only [curvature, zero_lt_one]
  have hlowerCurvature : 0 < lowerCurvature := by
    dsimp only [lowerCurvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hlowerCurvatureLeFour : lowerCurvature ≤ 4 := by
    dsimp only [lowerCurvature]
    calc
      pinchingConstant (I := I) hdim cov htor =
          sectionalCurvature (I := I) cov htor
            (minimumCurvatureFrame (I := I) hdim cov htor) :=
        (pinchingConstant_spec (I := I) hdim cov htor).1
      _ ≤ 4 := sectionalCurvature_le_four (I := I) cov htor hpinch _
  have hsqrtLowerLeTwo : Real.sqrt lowerCurvature ≤ 2 := by
    nlinarith [Real.sq_sqrt hlowerCurvature.le,
      Real.sqrt_nonneg lowerCurvature]
  have hhalfPiLeWindow :
      Real.pi / 2 ≤ Real.pi / Real.sqrt lowerCurvature := by
    apply (div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.2 hlowerCurvature)).2
    nlinarith [Real.pi_pos]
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
  have hfirstRadiusWindow : firstRadius < Real.pi / Real.sqrt curvature := by
    simpa only [curvature, Real.sqrt_one, div_one] using
      hfirstRadiusBound.trans (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)
  have hlastRadiusWindow : lastRadius < Real.pi / Real.sqrt curvature := by
    simpa only [curvature, Real.sqrt_one, div_one] using
      hlastRadiusBound.trans (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)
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
    sphericalInterpolationDirection_contDiffOn firstPoint lastPoint angle interval
      hhorizontalNonzero
  have hliftSmooth : CMDiff[interval] 1
      (fun time => expMap (I := I) (M := N) p
        (radiusPath time • directionPath time)) := by
    have htangentContDiff : ContDiffOn ℝ 1
        (fun time => radiusPath time • directionPath time) interval := by
      exact hradiusContDiff.smul hdirectionContDiff
    have hexponential : ContMDiff 𝓘(ℝ, TangentSpace I p) I 1
        (fun tangent => expMap (I := I) (M := N) p tangent) :=
      (expMapFiber_contMDiff_two (I := I) (M := N) p).of_le (by norm_num)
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
  have hfirstSin : 0 < Real.sin (Real.sqrt curvature * firstRadius) := by
    apply modelPolarPoint_sin_pos hcurvature hfirstRadiusPositive
    simpa only [curvature, Real.sqrt_one, div_one] using hfirstRadiusBound
  have hlastSin : 0 < Real.sin (Real.sqrt curvature * lastRadius) := by
    apply modelPolarPoint_sin_pos hcurvature hlastRadiusPositive
    simpa only [curvature, Real.sqrt_one, div_one] using hlastRadiusBound
  have hangularDirectionNonzero : ∀ time ∈ interval,
      angularDirection time ≠ 0 := by
    intro time htime
    exact sphericalInterpolationDirection_deriv_ne_zero curvature
      firstRadius lastRadius first last hanglePositive hanglePi hlinear
        hfirstSin hlastSin (hhorizontalNonzero time htime)
  have hradiusPositive : ∀ time ∈ interval, 0 < radiusPath time := by
    intro time htime
    change 0 < modelPolarRadius curvature
      (sphericalInterpolation firstPoint lastPoint angle time)
    exact modelPolarRadius_pos hcurvature _ (hheight time htime).2
  have hradiusNorth : ∀ time ∈ interval,
      radiusPath time < Real.pi / 2 / Real.sqrt curvature := by
    intro time htime
    change modelPolarRadius curvature
      (sphericalInterpolation firstPoint lastPoint angle time) < _
    exact modelPolarRadius_lt_pi_div_two_div_sqrt hcurvature _
      (hheight time htime).1
  have hradiusHalfPi : ∀ time ∈ interval, radiusPath time < Real.pi / 2 := by
    intro time htime
    simpa only [curvature, Real.sqrt_one, div_one] using hradiusNorth time htime
  have hradiusWindow : ∀ time ∈ interval,
      radiusPath time < Real.pi / Real.sqrt lowerCurvature := by
    intro time htime
    exact (hradiusHalfPi time htime).trans_le hhalfPiLeWindow
  have hradiusMeasurable : Measurable radiusPath := by
    unfold radiusPath sphericalInterpolationRadius sphericalInterpolationHeight
    fun_prop
  have hsnMeasurable : Measurable (sn 1) := by
    have hfunctions : sn 1 = Real.sin := by
      funext time
      rw [sn_of_pos zero_lt_one, Real.sqrt_one, one_mul, inv_one, mul_one]
    rw [hfunctions]
    fun_prop
  have hsnRadiusMeasurable : Measurable (fun time => sn 1 (radiusPath time)) :=
    hsnMeasurable.comp hradiusMeasurable
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).injective
  letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  letI : MeasurableSpace (TangentSpace I p) := borel _
  letI : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  have hmodelMeasurable : Measurable (fun time =>
      ENNReal.ofReal (Real.sqrt ((radialRate time) ^ 2 +
        (sn 1 (radiusPath time) * ‖angularDirection time‖) ^ 2))) := by
    apply ENNReal.measurable_ofReal.comp
    apply Real.continuous_sqrt.measurable.comp
    exact (measurable_deriv radiusPath).pow_const 2 |>.add
      ((hsnRadiusMeasurable.mul ((measurable_deriv directionPath).norm)).pow_const 2)
  have hmodelIntegral :
      ∫⁻ time in interval,
          ENNReal.ofReal (Real.sqrt ((radialRate time) ^ 2 +
            (sn 1 (radiusPath time) * ‖angularDirection time‖) ^ 2)) =
        ENNReal.ofReal (modelHingeDistance curvature firstRadius lastRadius
          first last) := by
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Icc
      (fun time htime => by
        simpa only [curvature] using congrArg ENNReal.ofReal
          (sphericalInterpolation_modelSpeed hcurvature firstPoint lastPoint
            hanglePositive hanglePi hfirstPointNorm hlastPointNorm hinner time
              (hheight time htime).1 (hheight time htime).2)),
      MeasureTheory.setLIntegral_const, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.sqrt curvature)]
    change ENNReal.ofReal ((1 / Real.sqrt curvature) * angle) =
      ENNReal.ofReal (angle / Real.sqrt curvature)
    rw [show (1 / Real.sqrt curvature) * angle =
      angle / Real.sqrt curvature by ring]
  have hmodelFinite :
      (∫⁻ time in interval,
          ENNReal.ofReal (Real.sqrt ((radialRate time) ^ 2 +
            (sn 1 (radiusPath time) * ‖angularDirection time‖) ^ 2))) ≠
        (⊤ : ENNReal) := by
    rw [hmodelIntegral]
    exact ENNReal.ofReal_ne_top
  have hcomparison := riemannianEDist_expMap_polarPath_lt_unitModelLength
    (I := I) (M := N) hdim cov htor hmet hpinch p radiusPath radialRate
      directionPath angularDirection hanglePositive hliftSmooth hradiusDerivative
      hdirectionDerivative hdirectionUnit horthogonal hangularDirectionNonzero
      hradiusPositive hradiusHalfPi hradiusWindow hmodelMeasurable hmodelFinite
  rw [hmodelIntegral] at hcomparison
  rw [hradiusFirst, hradiusLast, hdirectionFirst, hdirectionLast] at hcomparison
  have hconverted : ENNReal.ofReal
      (dist (expMap (I := I) (M := N) p (firstRadius • first))
        (expMap (I := I) (M := N) p (lastRadius • last))) <
      ENNReal.ofReal (modelHingeDistance 1 firstRadius lastRadius
        first last) := by
    simpa only [← IsRiemannianManifold.out, edist_dist] using hcomparison
  have hmodelPositive :
      0 < modelHingeDistance 1 firstRadius lastRadius first last := by
    simpa only [modelHingeDistance, Real.sqrt_one, div_one] using hanglePositive
  exact (ENNReal.ofReal_lt_ofReal_iff hmodelPositive).mp hconverted

set_option maxHeartbeats 6000000 in
theorem localStrictHingeDistanceInequality
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [RegularSpace N] [SigmaCompactSpace N]
    [Nonempty N]
    [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : N) (first last : TangentSpace I p)
    (firstRadius lastRadius : ℝ)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hfirstNeLast : first ≠ last) (hfirstNeNegLast : first ≠ -last)
    (hfirstRadiusPositive : 0 < firstRadius)
    (hlastRadiusPositive : 0 < lastRadius)
    (hfirstRadiusBound : firstRadius < Real.pi / 2)
    (hlastRadiusBound : lastRadius < Real.pi / 2) :
    dist
        (expMap (I := I) (M := N) p (firstRadius • first))
        (expMap (I := I) (M := N) p (lastRadius • last)) <
      modelHingeDistance 1 firstRadius lastRadius first last := by
  let curvature := (1 : ℝ)
  let firstPoint := modelPolarPoint curvature firstRadius first
  let lastPoint := modelPolarPoint curvature lastRadius last
  let angle := modelHingeAngle curvature firstRadius lastRadius first last
  have hcurvature : 0 < curvature := by simp only [curvature, zero_lt_one]
  have hlinear : LinearIndependent ℝ ![first, last] :=
    linearIndependent_unit_pair_of_ne_of_ne_neg hfirstUnit hlastUnit
      hfirstNeLast hfirstNeNegLast
  have hfirstPointNorm : ‖firstPoint‖ = 1 :=
    modelPolarPoint_norm curvature firstRadius first hfirstUnit
  have hlastPointNorm : ‖lastPoint‖ = 1 :=
    modelPolarPoint_norm curvature lastRadius last hlastUnit
  have hfirstHeight : 0 < firstPoint.fst := by
    apply modelPolarPoint_fst_pos hcurvature hfirstRadiusPositive
    simpa only [curvature, Real.sqrt_one, div_one] using hfirstRadiusBound
  have hlastHeight : 0 < lastPoint.fst := by
    apply modelPolarPoint_fst_pos hcurvature hlastRadiusPositive
    simpa only [curvature, Real.sqrt_one, div_one] using hlastRadiusBound
  have hmodelPointsNe : firstPoint ≠ lastPoint := by
    intro hpoints
    have hequal := modelPolarPoint_eq_of_northern hcurvature
      hfirstRadiusPositive hlastRadiusPositive
      (by simpa only [curvature, Real.sqrt_one, div_one] using hfirstRadiusBound)
      (by simpa only [curvature, Real.sqrt_one, div_one] using hlastRadiusBound)
      hfirstUnit hlastUnit hpoints
    exact hfirstNeLast hequal.2
  have hanglePositive : 0 < angle := by
    exact modelHingeAngle_pos_of_ne curvature firstRadius lastRadius first last
      hfirstUnit hlastUnit hmodelPointsNe
  have hanglePi : angle < Real.pi :=
    modelHingeAngle_lt_pi_of_fst_pos curvature firstRadius lastRadius first last
      hfirstUnit hlastUnit hfirstHeight hlastHeight
  have hdirectionInner : -1 < inner ℝ first last := by
    have hinnerNe : inner ℝ first last ≠ -1 := by
      exact fun hinner => hfirstNeNegLast
        ((inner_eq_neg_one_iff_of_norm_eq_one hfirstUnit hlastUnit).1 hinner)
    exact lt_of_le_of_ne
      (neg_one_le_real_inner_of_norm_eq_one hfirstUnit hlastUnit) hinnerNe.symm
  have hfirstSin : 0 < Real.sin (Real.sqrt curvature * firstRadius) := by
    apply modelPolarPoint_sin_pos hcurvature hfirstRadiusPositive
    simpa only [curvature, Real.sqrt_one, div_one] using hfirstRadiusBound
  have hlastSin : 0 < Real.sin (Real.sqrt curvature * lastRadius) := by
    apply modelPolarPoint_sin_pos hcurvature hlastRadiusPositive
    simpa only [curvature, Real.sqrt_one, div_one] using hlastRadiusBound
  have hinner : inner ℝ firstPoint lastPoint = Real.cos angle := by
    symm
    exact cos_modelHingeAngle curvature firstRadius lastRadius first last
      hfirstUnit hlastUnit
  have hheight : ∀ time ∈ Icc (0 : ℝ) angle,
      sphericalInterpolationHeight firstPoint lastPoint angle time ∈ Ioo (0 : ℝ) 1 := by
    intro time htime
    have hhorizontal :
        sphericalInterpolationHorizontal firstPoint lastPoint angle time ≠ 0 :=
      sphericalInterpolationHorizontal_ne_zero_of_inner_gt_neg_one
        curvature firstRadius lastRadius first last hanglePositive hanglePi
          hfirstUnit hlastUnit hdirectionInner hfirstSin hlastSin htime
    exact ⟨sphericalInterpolationHeight_pos firstPoint lastPoint hanglePositive
      hanglePi hfirstHeight hlastHeight htime,
      sphericalInterpolationHeight_lt_one_of_horizontal_ne_zero firstPoint lastPoint
        hanglePositive hanglePi hfirstPointNorm hlastPointNorm hinner hhorizontal⟩
  exact localStrictHingeDistanceInequality_of_northern hdim cov htor hmet
    hpinch p first last firstRadius lastRadius hfirstUnit hlastUnit hlinear
      hfirstRadiusPositive hlastRadiusPositive hfirstRadiusBound hlastRadiusBound
      hanglePositive hanglePi hheight



set_option maxHeartbeats 7000000 in
theorem localWeakHingeDistanceInequality_unitModel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [RegularSpace N] [SigmaCompactSpace N]
    [Nonempty N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : N) (first last : TangentSpace I p)
    (firstRadius lastRadius : ℝ)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hfirstRadiusPositive : 0 < firstRadius)
    (hlastRadiusPositive : 0 < lastRadius)
    (hfirstRadiusBound : firstRadius < Real.pi / 2)
    (hlastRadiusBound : lastRadius < Real.pi / 2) :
    dist
        (expMap (I := I) (M := N) p (firstRadius • first))
        (expMap (I := I) (M := N) p (lastRadius • last)) ≤
      modelHingeDistance 1 firstRadius lastRadius first last := by
  by_cases hsame : first = last
  · subst last
    have hactual := dist_expMap_same_direction_le_abs_sub
      (I := I) (N := N) p first hfirstUnit firstRadius lastRadius
    have hfirstPi : firstRadius ≤ Real.pi := by
      linarith [Real.pi_pos]
    have hlastPi : lastRadius ≤ Real.pi := by
      linarith [Real.pi_pos]
    have hmodel := modelHingeDistance_same (curvature := (1 : ℝ)) first
      zero_lt_one hfirstUnit hfirstRadiusPositive.le hlastRadiusPositive.le
      (by simpa only [Real.sqrt_one, div_one] using hfirstPi)
      (by simpa only [Real.sqrt_one, div_one] using hlastPi)
    rw [hmodel]
    exact hactual
  · by_cases hantipodal : first = -last
    · have hlast : last = -first := by
        simpa using (congrArg Neg.neg hantipodal).symm
      subst last
      have hfirstRadial := dist_expMap_unit_smul_le p first hfirstUnit
        hfirstRadiusPositive.le
      have hlastRadial := dist_expMap_unit_smul_le p (-first)
        (by simpa) hlastRadiusPositive.le
      have hsumBound : firstRadius + lastRadius ≤ Real.pi := by
        linarith [hfirstRadiusBound, hlastRadiusBound]
      calc
        dist (expMap (I := I) (M := N) p (firstRadius • first))
            (expMap (I := I) (M := N) p (lastRadius • -first)) ≤
            dist (expMap (I := I) (M := N) p (firstRadius • first)) p +
              dist p (expMap (I := I) (M := N) p (lastRadius • -first)) :=
          dist_triangle _ p _
        _ ≤ firstRadius + lastRadius := by
          exact add_le_add (by simpa only [dist_comm] using hfirstRadial) hlastRadial
        _ = modelHingeDistance 1 firstRadius lastRadius first (-first) :=
          (modelHingeDistance_antipodal first zero_lt_one hfirstUnit
            hfirstRadiusPositive.le hlastRadiusPositive.le
            (by simpa only [Real.sqrt_one, div_one] using hsumBound)).symm
    · exact (localStrictHingeDistanceInequality hdim cov htor hmet hpinch p
        first last firstRadius lastRadius hfirstUnit hlastUnit hsame hantipodal
        hfirstRadiusPositive hlastRadiusPositive hfirstRadiusBound
        hlastRadiusBound).le


set_option maxHeartbeats 6000000 in
theorem localWeakToponogovHinge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [RegularSpace N] [SigmaCompactSpace N]
    [Nonempty N]
    [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (vertex firstPoint lastPoint : N)
    (hfirst : firstPoint ≠ vertex) (hlast : lastPoint ≠ vertex)
    (hfirstBound : dist vertex firstPoint < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hlastBound : dist vertex lastPoint < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor)) :
    ∃ first last : TangentSpace I vertex,
      ‖first‖ = 1 ∧ ‖last‖ = 1 ∧
      expMap (I := I) (M := N) vertex ((dist vertex firstPoint) • first) =
        firstPoint ∧
      expMap (I := I) (M := N) vertex ((dist vertex lastPoint) • last) =
        lastPoint ∧
      dist firstPoint lastPoint ≤
        modelHingeDistance (pinchingConstant (I := I) hdim cov htor)
          (dist vertex firstPoint) (dist vertex lastPoint) first last := by
  obtain ⟨first, hfirstUnit, hfirstEndpoint⟩ :=
    exists_unit_expMap_vector (I := I) vertex firstPoint hfirst.symm
  obtain ⟨last, hlastUnit, hlastEndpoint⟩ :=
    exists_unit_expMap_vector (I := I) vertex lastPoint hlast.symm
  refine ⟨first, last, hfirstUnit, hlastUnit, hfirstEndpoint, hlastEndpoint, ?_⟩
  have hcomparison := localWeakHingeDistanceInequality hdim cov htor hmet hpinch vertex
    first last (dist vertex firstPoint) (dist vertex lastPoint)
      hfirstUnit hlastUnit (dist_pos.mpr hfirst.symm) (dist_pos.mpr hlast.symm)
      hfirstBound hlastBound
  simpa only [hfirstEndpoint, hlastEndpoint] using hcomparison

noncomputable def GlobalWeakHingeComparison [PseudoMetricSpace M] (curvature : ℝ) : Prop :=
  ∀ (vertex firstPoint lastPoint : M) (first last : TangentSpace I vertex),
    ‖first‖ = 1 → ‖last‖ = 1 →
    expMap (I := I) (M := M) vertex
        ((dist vertex firstPoint) • first) = firstPoint →
    expMap (I := I) (M := M) vertex
        ((dist vertex lastPoint) • last) = lastPoint →
    dist firstPoint lastPoint ≤ modelHingeDistance curvature
      (dist vertex firstPoint) (dist vertex lastPoint) first last

noncomputable def PositiveAngleGlobalWeakHingeComparison
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [PseudoMetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N]
    [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (curvature : ℝ) : Prop :=
  ∀ (vertex firstPoint lastPoint : N) (first last : TangentSpace I vertex),
    ‖first‖ = 1 → ‖last‖ = 1 →
    expMap (I := I) (M := N) vertex
        ((dist vertex firstPoint) • first) = firstPoint →
    expMap (I := I) (M := N) vertex
        ((dist vertex lastPoint) • last) = lastPoint →
    0 < dist vertex firstPoint → 0 < dist vertex lastPoint →
    0 < modelHingeAngle curvature (dist vertex firstPoint)
        (dist vertex lastPoint) first last →
    modelHingeAngle curvature (dist vertex firstPoint)
        (dist vertex lastPoint) first last < Real.pi →
    dist firstPoint lastPoint ≤ modelHingeDistance curvature
      (dist vertex firstPoint) (dist vertex lastPoint) first last

set_option maxHeartbeats 3000000 in
theorem dist_le_modelDiameter_of_positiveAngleGlobalWeakHingeComparison
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (hdim : 2 ≤ Module.finrank ℝ E) {curvature : ℝ}
    (hcurvature : 0 < curvature)
    (hcomparison : PositiveAngleGlobalWeakHingeComparison
      (I := I) (N := N) curvature)
    (p q : N) : dist p q ≤ Real.pi / Real.sqrt curvature := by
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  by_contra hbound
  have hpq : p ≠ q := by
    intro hpq
    subst q
    rw [dist_self] at hbound
    exact hbound (div_nonneg Real.pi_pos.le hsqrt.le)
  obtain ⟨direction, hdirectionUnit, hdirectionEndpoint⟩ :=
    exists_unit_expMap_vector (I := I) p q hpq
  obtain ⟨orthogonal, horthogonalUnit, horthogonal⟩ :=
    exists_unit_orthogonal (I := I) hdim p direction hdirectionUnit
  obtain ⟨localRadius, hlocalRadius, hlocalDistance⟩ :=
    dist_expMap_unit_smul_eq_of_lt_localRadius
      (I := I) p orthogonal horthogonalUnit
  let excess := dist p q - Real.pi / Real.sqrt curvature
  have hexcess : 0 < excess := by
    dsimp only [excess]
    exact sub_pos.mpr (lt_of_not_ge hbound)
  let angleRadius := Real.pi / 2 / Real.sqrt curvature
  have hangleRadius : 0 < angleRadius := by
    dsimp only [angleRadius]
    positivity
  let time := min localRadius (min angleRadius excess) / 2
  have hminimum : 0 < min localRadius (min angleRadius excess) :=
    lt_min hlocalRadius (lt_min hangleRadius hexcess)
  have htime : 0 < time := by
    dsimp only [time]
    linarith
  have htimeLocal : time < localRadius := by
    dsimp only [time]
    have := min_le_left localRadius (min angleRadius excess)
    linarith
  have htimeAngle : time < angleRadius := by
    dsimp only [time]
    have houter := min_le_right localRadius (min angleRadius excess)
    have hinner := min_le_left angleRadius excess
    linarith
  have htimeExcess : time < excess := by
    dsimp only [time]
    have houter := min_le_right localRadius (min angleRadius excess)
    have hinner := min_le_right angleRadius excess
    linarith
  let firstPoint := expMap (I := I) (M := N) p (time • orthogonal)
  have hfirstDistance : dist p firstPoint = time := by
    dsimp only [firstPoint]
    exact hlocalDistance time ⟨htime, htimeLocal⟩
  have hfirstEndpoint : expMap (I := I) (M := N) p
      ((dist p firstPoint) • orthogonal) = firstPoint := by
    rw [hfirstDistance]
  let firstAngle := Real.sqrt curvature * time
  have hfirstAnglePositive : 0 < firstAngle := by
    dsimp only [firstAngle]
    positivity
  have hfirstAngleHalfPi : firstAngle < Real.pi / 2 := by
    have hscaled := (lt_div_iff₀ hsqrt).mp htimeAngle
    simpa only [firstAngle, mul_comm] using hscaled
  have hfirstAnglePi : firstAngle ≤ Real.pi := by
    linarith [Real.pi_pos]
  have hfirstCosPositive : 0 < Real.cos firstAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hfirstAngleHalfPi⟩
  have hfirstCosLtOne : Real.cos firstAngle < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi
      (le_refl (0 : ℝ)) hfirstAnglePi hfirstAnglePositive
  let lastAngle := Real.sqrt curvature * dist p q
  have hmodelInner : inner ℝ
      (modelPolarPoint curvature (dist p firstPoint) orthogonal)
      (modelPolarPoint curvature (dist p q) direction) =
        Real.cos firstAngle * Real.cos lastAngle := by
    rw [modelPolarPoint_inner, horthogonal, mul_zero, add_zero, hfirstDistance]
  have hmodelInnerAbs :
      |inner ℝ (modelPolarPoint curvature (dist p firstPoint) orthogonal)
        (modelPolarPoint curvature (dist p q) direction)| < 1 := by
    rw [hmodelInner, abs_mul, abs_of_pos hfirstCosPositive]
    exact mul_lt_one_of_nonneg_of_lt_one_left hfirstCosPositive.le hfirstCosLtOne
      (Real.abs_cos_le_one lastAngle)
  have hmodelInnerBounds :
      -1 < inner ℝ (modelPolarPoint curvature (dist p firstPoint) orthogonal)
        (modelPolarPoint curvature (dist p q) direction) ∧
      inner ℝ (modelPolarPoint curvature (dist p firstPoint) orthogonal)
        (modelPolarPoint curvature (dist p q) direction) < 1 :=
    (abs_lt).mp hmodelInnerAbs
  have hanglePositive : 0 < modelHingeAngle curvature
      (dist p firstPoint) (dist p q) orthogonal direction := by
    unfold modelHingeAngle
    exact Real.arccos_pos.2 hmodelInnerBounds.2
  have hanglePi : modelHingeAngle curvature
      (dist p firstPoint) (dist p q) orthogonal direction < Real.pi := by
    unfold modelHingeAngle
    exact Real.arccos_lt_pi.2 hmodelInnerBounds.1
  have hcomparisonApplied := hcomparison p firstPoint q orthogonal direction
    horthogonalUnit hdirectionUnit hfirstEndpoint hdirectionEndpoint
    (hfirstDistance.trans_gt htime) (dist_pos.mpr hpq) hanglePositive hanglePi
  have hmodelBound : modelHingeDistance curvature
      (dist p firstPoint) (dist p q) orthogonal direction ≤
        Real.pi / Real.sqrt curvature := by
    unfold modelHingeDistance
    exact div_le_div_of_nonneg_right
      (modelHingeAngle_le_pi curvature (dist p firstPoint) (dist p q)
        orthogonal direction) hsqrt.le
  have htriangle : dist p q ≤ dist p firstPoint + dist firstPoint q :=
    dist_triangle p firstPoint q
  rw [hfirstDistance] at htriangle
  dsimp only [excess] at htimeExcess
  linarith
theorem modelHingeDistance_zero_left
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature radius : ℝ} (first last : V)
    (hcurvature : 0 < curvature) (hlastUnit : ‖last‖ = 1)
    (hradius : 0 ≤ radius)
    (hradiusBound : radius ≤ Real.pi / Real.sqrt curvature) :
    modelHingeDistance curvature 0 radius first last = radius := by
  calc
    modelHingeDistance curvature 0 radius first last =
        modelHingeDistance curvature 0 radius last last := by
      unfold modelHingeDistance modelHingeAngle
      simp only [modelPolarPoint_inner, mul_zero, Real.sin_zero, zero_mul, add_zero]
    _ = |radius - 0| := modelHingeDistance_same last hcurvature hlastUnit
      (le_refl 0) hradius (by positivity) hradiusBound
    _ = radius := by rw [sub_zero, abs_of_nonneg hradius]

theorem modelHingeDistance_zero_right
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature radius : ℝ} (first last : V)
    (hcurvature : 0 < curvature) (hfirstUnit : ‖first‖ = 1)
    (hradius : 0 ≤ radius)
    (hradiusBound : radius ≤ Real.pi / Real.sqrt curvature) :
    modelHingeDistance curvature radius 0 first last = radius := by
  calc
    modelHingeDistance curvature radius 0 first last =
        modelHingeDistance curvature radius 0 first first := by
      unfold modelHingeDistance modelHingeAngle
      simp only [modelPolarPoint_inner, mul_zero, Real.sin_zero, zero_mul, add_zero]
    _ = |0 - radius| := modelHingeDistance_same first hcurvature hfirstUnit
      hradius (le_refl 0) hradiusBound (by positivity)
    _ = radius := by simp only [zero_sub, abs_neg, abs_of_nonneg hradius]

set_option maxHeartbeats 6000000 in
theorem globalWeakHingeComparison_of_positiveAngle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (hdim : 2 ≤ Module.finrank ℝ E) {curvature : ℝ}
    (hcurvature : 0 < curvature)
    (hcomparison : PositiveAngleGlobalWeakHingeComparison
      (I := I) (N := N) curvature) :
    GlobalWeakHingeComparison (I := I) (M := N) curvature := by
  intro vertex firstPoint lastPoint first last hfirstUnit hlastUnit
    hfirstEndpoint hlastEndpoint
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hdiameter : ∀ p q : N, dist p q ≤ Real.pi / Real.sqrt curvature :=
    dist_le_modelDiameter_of_positiveAngleGlobalWeakHingeComparison
      (I := I) hdim hcurvature hcomparison
  have hfirstRadiusBound := hdiameter vertex firstPoint
  have hlastRadiusBound := hdiameter vertex lastPoint
  by_cases hfirstRadiusZero : dist vertex firstPoint = 0
  · have hfirstPoint : firstPoint = vertex := by
      apply dist_eq_zero.mp
      simpa only [dist_comm] using hfirstRadiusZero
    subst firstPoint
    rw [dist_self]
    rw [modelHingeDistance_zero_left first last hcurvature hlastUnit
      (dist_nonneg) hlastRadiusBound]
  by_cases hlastRadiusZero : dist vertex lastPoint = 0
  · have hlastPoint : lastPoint = vertex := by
      apply dist_eq_zero.mp
      simpa only [dist_comm] using hlastRadiusZero
    subst lastPoint
    rw [dist_self]
    rw [modelHingeDistance_zero_right first last hcurvature hfirstUnit
      (dist_nonneg) hfirstRadiusBound]
    rw [dist_comm]
  have hfirstRadiusPositive : 0 < dist vertex firstPoint :=
    lt_of_le_of_ne dist_nonneg (Ne.symm hfirstRadiusZero)
  have hlastRadiusPositive : 0 < dist vertex lastPoint :=
    lt_of_le_of_ne dist_nonneg (Ne.symm hlastRadiusZero)
  let angle := modelHingeAngle curvature (dist vertex firstPoint)
    (dist vertex lastPoint) first last
  have hangleNonnegative : 0 ≤ angle :=
    modelHingeAngle_nonneg curvature (dist vertex firstPoint)
      (dist vertex lastPoint) first last
  have hangleBound : angle ≤ Real.pi :=
    modelHingeAngle_le_pi curvature (dist vertex firstPoint)
      (dist vertex lastPoint) first last
  by_cases hangleZero : angle = 0
  · have hfirstModelNorm := modelPolarPoint_norm curvature
      (dist vertex firstPoint) first hfirstUnit
    have hlastModelNorm := modelPolarPoint_norm curvature
      (dist vertex lastPoint) last hlastUnit
    have hinnerLower : 1 ≤ inner ℝ
        (modelPolarPoint curvature (dist vertex firstPoint) first)
        (modelPolarPoint curvature (dist vertex lastPoint) last) := by
      exact Real.arccos_eq_zero.mp hangleZero
    have hinnerUpper : inner ℝ
        (modelPolarPoint curvature (dist vertex firstPoint) first)
        (modelPolarPoint curvature (dist vertex lastPoint) last) ≤ 1 :=
      real_inner_le_one_of_norm_eq_one hfirstModelNorm hlastModelNorm
    have hmodelPoints : modelPolarPoint curvature (dist vertex firstPoint) first =
        modelPolarPoint curvature (dist vertex lastPoint) last := by
      apply (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ)
        hfirstModelNorm hlastModelNorm).mp
      exact le_antisymm hinnerUpper hinnerLower
    have hradii : dist vertex firstPoint = dist vertex lastPoint := by
      have hradius := congrArg (modelPolarRadius curvature) hmodelPoints
      rw [modelPolarRadius_modelPolarPoint hcurvature hfirstRadiusPositive.le
        hfirstRadiusBound first,
        modelPolarRadius_modelPolarPoint hcurvature hlastRadiusPositive.le
          hlastRadiusBound last] at hradius
      exact hradius
    by_cases hradiusStrict : dist vertex firstPoint < Real.pi / Real.sqrt curvature
    · have hdirections : first = last := by
        have hdirection := congrArg modelPolarDirection hmodelPoints
        rw [modelPolarDirection_modelPolarPoint hcurvature hfirstRadiusPositive
          hradiusStrict first hfirstUnit,
          modelPolarDirection_modelPolarPoint hcurvature hlastRadiusPositive
            (hradii ▸ hradiusStrict) last hlastUnit] at hdirection
        exact hdirection
      have hpoints : firstPoint = lastPoint := by
        rw [← hfirstEndpoint, ← hlastEndpoint, hradii, hdirections]
      subst lastPoint
      simpa only [dist_self] using modelHingeDistance_nonneg curvature
        (dist vertex firstPoint) (dist vertex firstPoint) first last
    · have hfirstRadius : dist vertex firstPoint = Real.pi / Real.sqrt curvature :=
        le_antisymm hfirstRadiusBound (le_of_not_gt hradiusStrict)
      have hlastRadius : dist vertex lastPoint = Real.pi / Real.sqrt curvature := by
        rw [← hradii, hfirstRadius]
      by_cases hpoints : firstPoint = lastPoint
      · subst lastPoint
        simpa only [dist_self] using modelHingeDistance_nonneg curvature
          (dist vertex firstPoint) (dist vertex firstPoint) first last
      · let separation := dist firstPoint lastPoint
        have hseparation : 0 < separation := dist_pos.mpr hpoints
        let shortening := separation / 3
        have hshortening : 0 < shortening := by
          dsimp only [shortening]
          positivity
        have hseparationBound := hdiameter firstPoint lastPoint
        have hshorteningRadius : shortening < dist vertex firstPoint := by
          dsimp only [shortening]
          rw [hfirstRadius]
          linarith
        let shortenedRadius := dist vertex firstPoint - shortening
        have hshortenedRadius : 0 < shortenedRadius := by
          dsimp only [shortenedRadius]
          linarith
        have hshortenedRadiusLe : shortenedRadius ≤ dist vertex firstPoint := by
          dsimp only [shortenedRadius]
          linarith
        let shortenedPoint := expMap (I := I) (M := N) vertex
          (shortenedRadius • first)
        have hshortenedDistanceUpper : dist vertex shortenedPoint ≤ shortenedRadius := by
          dsimp only [shortenedPoint]
          exact dist_expMap_unit_smul_le vertex first hfirstUnit
            hshortenedRadius.le
        have hshortenedToFirst : dist shortenedPoint firstPoint ≤ shortening := by
          have hradial := dist_expMap_same_direction_le_sub
            (I := I) (N := N) vertex first hfirstUnit hshortenedRadiusLe
          rw [hfirstEndpoint] at hradial
          have harith : dist vertex firstPoint - shortenedRadius = shortening := by
            dsimp only [shortenedRadius]
            ring
          rw [harith] at hradial
          exact hradial
        have hshortenedDistance : dist vertex shortenedPoint = shortenedRadius := by
          have htriangle := dist_triangle vertex shortenedPoint firstPoint
          rw [hfirstRadius] at htriangle
          linarith
        have hshortenedEndpoint : expMap (I := I) (M := N) vertex
            ((dist vertex shortenedPoint) • first) = shortenedPoint := by
          rw [hshortenedDistance]
        have hradiusAngle : Real.sqrt curvature * dist vertex firstPoint = Real.pi := by
          rw [hfirstRadius]
          field_simp
        have hmodelDiameterAngle :
            Real.sqrt curvature * (Real.pi / Real.sqrt curvature) = Real.pi := by
          field_simp
        have hmodelReplace : modelHingeDistance curvature shortenedRadius
            (dist vertex lastPoint) first last =
            modelHingeDistance curvature shortenedRadius
              (dist vertex firstPoint) first first := by
          unfold modelHingeDistance modelHingeAngle
          rw [modelPolarPoint_inner, modelPolarPoint_inner, hlastRadius,
            hfirstRadius, hmodelDiameterAngle, Real.sin_pi]
          ring_nf
        have hmodelDistance : modelHingeDistance curvature shortenedRadius
            (dist vertex lastPoint) first last = shortening := by
          rw [hmodelReplace, modelHingeDistance_same first hcurvature hfirstUnit
            hshortenedRadius.le hfirstRadiusPositive.le
            (hshortenedRadiusLe.trans hfirstRadiusBound) hfirstRadiusBound]
          dsimp only [shortenedRadius]
          rw [abs_of_nonneg]
          · ring
          · linarith
        have hshortenedAngleEq : modelHingeAngle curvature shortenedRadius
            (dist vertex lastPoint) first last =
              shortening * Real.sqrt curvature := by
          change modelHingeAngle curvature shortenedRadius
            (dist vertex lastPoint) first last / Real.sqrt curvature =
              shortening at hmodelDistance
          exact (div_eq_iff hsqrt.ne').mp hmodelDistance
        have hshortenedAnglePositive : 0 < modelHingeAngle curvature
            (dist vertex shortenedPoint) (dist vertex lastPoint) first last := by
          rw [hshortenedDistance]
          rw [hshortenedAngleEq]
          positivity
        have hshortenedAnglePi : modelHingeAngle curvature
            (dist vertex shortenedPoint) (dist vertex lastPoint) first last <
              Real.pi := by
          rw [hshortenedDistance]
          have hshorteningModel : shortening < Real.pi / Real.sqrt curvature := by
            rw [← hfirstRadius]
            exact hshorteningRadius
          have hscaled := (lt_div_iff₀ hsqrt).mp hshorteningModel
          rw [hshortenedAngleEq]
          simpa only [mul_comm] using hscaled
        have hshortenedComparison := hcomparison vertex shortenedPoint lastPoint
          first last hfirstUnit hlastUnit hshortenedEndpoint hlastEndpoint
          (hshortenedDistance.trans_gt hshortenedRadius)
          hlastRadiusPositive hshortenedAnglePositive hshortenedAnglePi
        rw [hshortenedDistance, hmodelDistance] at hshortenedComparison
        have hfinalTriangle := dist_triangle firstPoint shortenedPoint lastPoint
        have hfirstToShortened : dist firstPoint shortenedPoint ≤ shortening := by
          simpa only [dist_comm] using hshortenedToFirst
        have hfinalBound := hfinalTriangle.trans
          (add_le_add hfirstToShortened hshortenedComparison)
        dsimp only [separation, shortening] at hseparation hfinalBound
        linarith
  · have hanglePositive : 0 < angle :=
      lt_of_le_of_ne hangleNonnegative (Ne.symm hangleZero)
    by_cases hanglePiEq : angle = Real.pi
    · have hactual := hdiameter firstPoint lastPoint
      have hmodel : modelHingeDistance curvature (dist vertex firstPoint)
          (dist vertex lastPoint) first last = Real.pi / Real.sqrt curvature := by
        unfold modelHingeDistance
        change angle / Real.sqrt curvature = Real.pi / Real.sqrt curvature
        rw [hanglePiEq]
      exact hactual.trans_eq hmodel.symm
    · have hanglePi : angle < Real.pi :=
        lt_of_le_of_ne hangleBound hanglePiEq
      exact hcomparison vertex firstPoint lastPoint first last hfirstUnit hlastUnit
        hfirstEndpoint hlastEndpoint hfirstRadiusPositive hlastRadiusPositive
        hanglePositive hanglePi

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem inner_deriv_unitPath_eq_zero
    (p : M) (directionPath : ℝ → TangentSpace I p)
    (hdirectionSmooth : ContDiff ℝ 1 directionPath)
    (hdirectionUnit : ∀ parameter, ‖directionPath parameter‖ = 1)
    (parameter : ℝ) :
    inner ℝ (deriv directionPath parameter) (directionPath parameter) = 0 := by
  have hdifferentiable : DifferentiableAt ℝ directionPath parameter :=
    hdirectionSmooth.differentiable (by norm_num) parameter
  have hinner := hdifferentiable.hasDerivAt.inner ℝ hdifferentiable.hasDerivAt
  have hinnerFunction : (fun current => inner ℝ
      (directionPath current) (directionPath current)) = fun _ => (1 : ℝ) := by
    funext current
    rw [real_inner_self_eq_norm_sq, hdirectionUnit current]
    norm_num
  have hinnerDerivative : deriv (fun current => inner ℝ
      (directionPath current) (directionPath current)) parameter = 0 := by
    rw [hinnerFunction, deriv_const]
  have hsum := hinner.deriv
  rw [hinnerDerivative, real_inner_comm (directionPath parameter)
    (deriv directionPath parameter)] at hsum
  rw [real_inner_comm]
  linarith

set_option maxHeartbeats 4000000 in
theorem localWeakRadialSweepDistanceInequality
    [RegularSpace M] [SigmaCompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (directionPath : ℝ → TangentSpace I p)
    {firstParameter lastParameter firstRadius lastRadius : ℝ}
    (hparameters : firstParameter ≤ lastParameter)
    (hdirectionSmooth : ContMDiff 𝓘(ℝ, ℝ)
      𝓘(ℝ, TangentSpace I p) 1 directionPath)
    (hdirectionUnit : ∀ parameter ∈ Icc firstParameter lastParameter,
      ‖directionPath parameter‖ = 1)
    (hdirectionNormal : ∀ parameter ∈ Icc firstParameter lastParameter,
      inner ℝ
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p)
            directionPath parameter 1)
          (directionPath parameter) = 0)
    (hfirstRadius : 0 < firstRadius) (hradii : firstRadius ≤ lastRadius)
    (hlastRadius : lastRadius < Real.pi / 2)
    (hwindow : lastRadius < Real.pi /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor)) :
    ENNReal.ofReal
          (sn (pinchingConstant (I := I) hdim cov htor) firstRadius) *
        Manifold.riemannianEDist I
          (geodesic (I := I) (M := M) p
            (directionPath firstParameter) lastRadius)
          (geodesic (I := I) (M := M) p
            (directionPath lastParameter) lastRadius) ≤
      ENNReal.ofReal
          (sn (pinchingConstant (I := I) hdim cov htor) lastRadius) *
        Manifold.pathELength I
          (fun parameter => geodesic (I := I) (M := M) p
            (directionPath parameter) firstRadius)
          firstParameter lastParameter := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  let innerBoundary : ℝ → M :=
    (fun tangent => geodesic (I := I) (M := M) p tangent firstRadius) ∘
      directionPath
  let outerBoundary : ℝ → M :=
    (fun tangent => geodesic (I := I) (M := M) p tangent lastRadius) ∘
      directionPath
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hfirstWindow : firstRadius < Real.pi / Real.sqrt curvature :=
    hradii.trans_lt hwindow
  have hlastRadiusPos : 0 < lastRadius := hfirstRadius.trans_le hradii
  have hinnerScale : 0 ≤ sn curvature firstRadius :=
    (sn_pos hcurvature hfirstRadius hfirstWindow).le
  have houterScale : 0 ≤ sn curvature lastRadius :=
    (sn_pos hcurvature hlastRadiusPos hwindow).le
  have hfixedLast : ContMDiff 𝓘(ℝ, TangentSpace I p) I 1
      (fun tangent => geodesic (I := I) (M := M) p tangent lastRadius) := by
    intro tangent
    exact (geodesic_fixedTime_contMDiffAt_two
      (I := I) (M := M) p tangent lastRadius).of_le (by norm_num)
  have houterSmooth : CMDiff[Icc firstParameter lastParameter] 1 outerBoundary := by
    have hcomp := hfixedLast.comp_contMDiffOn
      (s := Icc firstParameter lastParameter)
        hdirectionSmooth.contMDiffOn
    exact hcomp
  have hspeed : ∀ parameter ∈ Icc firstParameter lastParameter,
      sn curvature firstRadius *
          ‖mfderiv 𝓘(ℝ, ℝ) I outerBoundary parameter 1‖ ≤
        sn curvature lastRadius *
          ‖mfderiv 𝓘(ℝ, ℝ) I innerBoundary parameter 1‖ := by
    intro parameter hparameter
    rw [show mfderiv 𝓘(ℝ, ℝ) I outerBoundary parameter 1 =
        geodesicTimeTangentMap (I := I) (M := M) p
          (directionPath parameter) lastRadius
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p)
            directionPath parameter 1) by
        exact mfderiv_geodesic_endpointSweep
          (I := I) (M := M) p directionPath lastRadius parameter
            (hdirectionSmooth.contMDiffAt.mdifferentiableAt (by norm_num)),
      show mfderiv 𝓘(ℝ, ℝ) I innerBoundary parameter 1 =
        geodesicTimeTangentMap (I := I) (M := M) p
          (directionPath parameter) firstRadius
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p)
            directionPath parameter 1) by
        exact mfderiv_geodesic_endpointSweep
          (I := I) (M := M) p directionPath firstRadius parameter
            (hdirectionSmooth.contMDiffAt.mdifferentiableAt (by norm_num))]
    exact localWeakRadialGeodesicTangentInequality
      (I := I) (M := M) hdim cov htor hmet hpinch p
        (directionPath parameter)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p)
          directionPath parameter 1)
        (hdirectionUnit parameter hparameter)
        (hdirectionNormal parameter hparameter)
        hfirstRadius hradii hlastRadius hwindow
  change ENNReal.ofReal (sn curvature firstRadius) *
      Manifold.riemannianEDist I (outerBoundary firstParameter)
        (outerBoundary lastParameter) ≤
    ENNReal.ofReal (sn curvature lastRadius) *
      Manifold.pathELength I innerBoundary firstParameter lastParameter
  have hdistance : Manifold.riemannianEDist I
      (outerBoundary firstParameter) (outerBoundary lastParameter) ≤
      Manifold.pathELength I outerBoundary firstParameter lastParameter :=
    Manifold.riemannianEDist_le_pathELength
      houterSmooth rfl rfl hparameters
  have hscaledDistance : ENNReal.ofReal (sn curvature firstRadius) *
      Manifold.riemannianEDist I (outerBoundary firstParameter)
        (outerBoundary lastParameter) ≤
      ENNReal.ofReal (sn curvature firstRadius) *
        Manifold.pathELength I outerBoundary firstParameter lastParameter := by
    gcongr
  apply hscaledDistance.trans
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
    Manifold.pathELength_eq_lintegral_mfderiv_Icc,
    ← MeasureTheory.lintegral_const_mul'
      (μ := volume.restrict (Icc firstParameter lastParameter))
      (ENNReal.ofReal (sn curvature firstRadius))
      (fun parameter => ‖mfderiv 𝓘(ℝ, ℝ) I outerBoundary parameter 1‖ₑ)
      ENNReal.ofReal_ne_top,
    ← MeasureTheory.lintegral_const_mul'
      (μ := volume.restrict (Icc firstParameter lastParameter))
      (ENNReal.ofReal (sn curvature lastRadius))
      (fun parameter => ‖mfderiv 𝓘(ℝ, ℝ) I innerBoundary parameter 1‖ₑ)
      ENNReal.ofReal_ne_top]
  apply MeasureTheory.setLIntegral_mono' measurableSet_Icc
  intro parameter hparameter
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hinnerScale,
    ← ofReal_norm, ← ENNReal.ofReal_mul houterScale]
  exact ENNReal.ofReal_le_ofReal (hspeed parameter hparameter)

set_option maxHeartbeats 4000000 in
theorem globalWeakRadialSweepDistanceInequality
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [RegularSpace N] [SigmaCompactSpace N]
    [Nonempty N]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : N) (directionPath : ℝ → TangentSpace I p)
    {firstParameter lastParameter firstRadius lastRadius : ℝ}
    (hparameters : firstParameter ≤ lastParameter)
    (hdirectionSmooth : ContMDiff 𝓘(ℝ, ℝ)
      𝓘(ℝ, TangentSpace I p) 1 directionPath)
    (hdirectionUnit : ∀ parameter ∈ Icc firstParameter lastParameter,
      ‖directionPath parameter‖ = 1)
    (hdirectionNormal : ∀ parameter ∈ Icc firstParameter lastParameter,
      inner ℝ
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p)
            directionPath parameter 1)
          (directionPath parameter) = 0)
    (hfirstRadius : 0 < firstRadius) (hradii : firstRadius ≤ lastRadius)
    (hlastRadius : lastRadius < Real.pi / 2)
    (hwindow : lastRadius < Real.pi /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor)) :
    ENNReal.ofReal
        (sn (pinchingConstant (I := I) hdim cov htor) firstRadius *
          dist
            (geodesic (I := I) (M := N) p
              (directionPath firstParameter) lastRadius)
            (geodesic (I := I) (M := N) p
              (directionPath lastParameter) lastRadius)) ≤
      ENNReal.ofReal
          (sn (pinchingConstant (I := I) hdim cov htor) lastRadius) *
        Manifold.pathELength I
          (fun parameter => geodesic (I := I) (M := N) p
            (directionPath parameter) firstRadius)
          firstParameter lastParameter := by
  have hcurvature : 0 < pinchingConstant (I := I) hdim cov htor := by
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hfirstWindow : firstRadius < Real.pi /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor) :=
    hradii.trans_lt hwindow
  have hfirstScale : 0 ≤
      sn (pinchingConstant (I := I) hdim cov htor) firstRadius :=
    (sn_pos hcurvature hfirstRadius hfirstWindow).le
  simpa only [← IsRiemannianManifold.out, edist_dist,
    ← ENNReal.ofReal_mul hfirstScale] using
    (localWeakRadialSweepDistanceInequality
      (I := I) (M := N) hdim cov htor hmet hpinch p directionPath
        hparameters hdirectionSmooth hdirectionUnit hdirectionNormal
        hfirstRadius hradii hlastRadius hwindow)

set_option maxHeartbeats 4000000 in
theorem globalWeakRadialSweepDistance_le_of_inner_pathELength
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [RegularSpace N] [SigmaCompactSpace N]
    [Nonempty N]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : N) (directionPath : ℝ → TangentSpace I p)
    {firstParameter lastParameter firstRadius lastRadius innerLength : ℝ}
    (hparameters : firstParameter ≤ lastParameter)
    (hdirectionSmooth : ContMDiff 𝓘(ℝ, ℝ)
      𝓘(ℝ, TangentSpace I p) 1 directionPath)
    (hdirectionUnit : ∀ parameter ∈ Icc firstParameter lastParameter,
      ‖directionPath parameter‖ = 1)
    (hdirectionNormal : ∀ parameter ∈ Icc firstParameter lastParameter,
      inner ℝ
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p)
            directionPath parameter 1)
          (directionPath parameter) = 0)
    (hfirstRadius : 0 < firstRadius) (hradii : firstRadius ≤ lastRadius)
    (hlastRadius : lastRadius < Real.pi / 2)
    (hwindow : lastRadius < Real.pi /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hinnerLength : 0 ≤ innerLength)
    (hpathLength : Manifold.pathELength I
      (fun parameter => geodesic (I := I) (M := N) p
        (directionPath parameter) firstRadius)
      firstParameter lastParameter = ENNReal.ofReal innerLength) :
    sn (pinchingConstant (I := I) hdim cov htor) firstRadius *
        dist
          (geodesic (I := I) (M := N) p
            (directionPath firstParameter) lastRadius)
          (geodesic (I := I) (M := N) p
            (directionPath lastParameter) lastRadius) ≤
      sn (pinchingConstant (I := I) hdim cov htor) lastRadius *
        innerLength := by
  have hcurvature : 0 < pinchingConstant (I := I) hdim cov htor := by
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hlastRadiusPos : 0 < lastRadius := hfirstRadius.trans_le hradii
  have hlastScale : 0 ≤
      sn (pinchingConstant (I := I) hdim cov htor) lastRadius :=
    (sn_pos hcurvature hlastRadiusPos hwindow).le
  have hcomparison := globalWeakRadialSweepDistanceInequality
    (I := I) (N := N) hdim cov htor hmet hpinch p directionPath
      hparameters hdirectionSmooth hdirectionUnit hdirectionNormal
      hfirstRadius hradii hlastRadius hwindow
  rw [hpathLength, ← ENNReal.ofReal_mul hlastScale] at hcomparison
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hlastScale hinnerLength)).mp
    hcomparison

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem endpointDistance_le_of_scaled_mfderiv_norm
    (innerBoundary outerBoundary : ℝ → M)
    {firstParameter lastParameter innerScale outerScale : ℝ}
    (hparameters : firstParameter ≤ lastParameter)
    (houterSmooth : CMDiff[Icc firstParameter lastParameter] 1 outerBoundary)
    (hinnerScale : 0 ≤ innerScale) (houterScale : 0 ≤ outerScale)
    (hspeed : ∀ parameter ∈ Icc firstParameter lastParameter,
      innerScale * ‖mfderiv 𝓘(ℝ, ℝ) I outerBoundary parameter 1‖ ≤
        outerScale * ‖mfderiv 𝓘(ℝ, ℝ) I innerBoundary parameter 1‖) :
    ENNReal.ofReal innerScale *
        Manifold.riemannianEDist I (outerBoundary firstParameter)
          (outerBoundary lastParameter) ≤
      ENNReal.ofReal outerScale *
        Manifold.pathELength I innerBoundary firstParameter lastParameter := by
  have hdistance : Manifold.riemannianEDist I
      (outerBoundary firstParameter) (outerBoundary lastParameter) ≤
      Manifold.pathELength I outerBoundary firstParameter lastParameter := by
    exact Manifold.riemannianEDist_le_pathELength houterSmooth rfl rfl hparameters
  have hscaledDistance : ENNReal.ofReal innerScale *
      Manifold.riemannianEDist I (outerBoundary firstParameter)
        (outerBoundary lastParameter) ≤
      ENNReal.ofReal innerScale *
        Manifold.pathELength I outerBoundary firstParameter lastParameter := by
    gcongr
  apply hscaledDistance.trans
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
    Manifold.pathELength_eq_lintegral_mfderiv_Icc,
    ← MeasureTheory.lintegral_const_mul'
      (μ := volume.restrict (Icc firstParameter lastParameter))
      (ENNReal.ofReal innerScale)
      (fun parameter => ‖mfderiv 𝓘(ℝ, ℝ) I outerBoundary parameter 1‖ₑ)
      ENNReal.ofReal_ne_top,
    ← MeasureTheory.lintegral_const_mul'
      (μ := volume.restrict (Icc firstParameter lastParameter))
      (ENNReal.ofReal outerScale)
      (fun parameter => ‖mfderiv 𝓘(ℝ, ℝ) I innerBoundary parameter 1‖ₑ)
      ENNReal.ofReal_ne_top]
  apply MeasureTheory.setLIntegral_mono' measurableSet_Icc
  intro parameter hparameter
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hinnerScale,
    ← ofReal_norm, ← ENNReal.ofReal_mul houterScale]
  exact ENNReal.ofReal_le_ofReal (hspeed parameter hparameter)

set_option maxHeartbeats 3000000 in
theorem localStrictHingeJacobiInequality
    [RegularSpace M] [SigmaCompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    {source first last : ℝ} (hsourceFirst : source < first)
    (hfirstLast : first ≤ last)
    (hlast : last < source + Real.pi / 2)
    (hwindow : last - source < Real.pi /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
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
      inner ℝ (jacobi time) (curveVelocity (I := I) curve time) = 0)
    (hfirstNonzero : jacobi first ≠ 0)
    (hmodelAngle :
      sn (pinchingConstant (I := I) hdim cov htor) (last - source) *
          sn 1 (first - source) <
        sn 1 (last - source) *
          sn (pinchingConstant (I := I) hdim cov htor) (first - source)) :
    sn 1 (first - source) * ‖jacobi last‖ <
      sn 1 (last - source) * ‖jacobi first‖ := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hsourceLast : source < last := hsourceFirst.trans_le hfirstLast
  have hfirstWindow : first - source < Real.pi / Real.sqrt curvature :=
    (sub_le_sub_right hfirstLast source).trans_lt hwindow
  have hfirstModelPos : 0 < sn curvature (first - source) :=
    sn_pos hcurvature (sub_pos.mpr hsourceFirst) hfirstWindow
  have honeSqrt : Real.sqrt (1 : ℝ) = 1 := Real.sqrt_one
  have hlastOneWindow : last - source < Real.pi / Real.sqrt (1 : ℝ) := by
    rw [honeSqrt, div_one]
    have hsqrtOne : 1 < Real.sqrt curvature := by
      apply (Real.lt_sqrt zero_le_one).2
      simpa only [one_pow] using
        one_lt_pinchingConstant (I := I) hdim cov htor hpinch
    have hsqrtPos : 0 < Real.sqrt curvature := zero_lt_one.trans hsqrtOne
    have hpiDiv : Real.pi / Real.sqrt curvature < Real.pi := by
      rw [div_lt_iff₀ hsqrtPos]
      nlinarith [Real.pi_pos]
    exact hwindow.trans hpiDiv
  have hfirstOnePos : 0 < sn 1 (first - source) :=
    sn_pos zero_lt_one (sub_pos.mpr hsourceFirst)
      ((sub_le_sub_right hfirstLast source).trans_lt hlastOneWindow)
  have hfirstNormPos : 0 < ‖jacobi first‖ := norm_pos_iff.mpr hfirstNonzero
  have hweak := localWeakHingeJacobiInequality
    (I := I) (M := M) hdim cov htor hmet hpinch curve jacobi
      hsourceFirst hfirstLast hlast hwindow hgeodesic hcurve hposition
      hvelocityParallel hvelocityUnit hjacobi hsourceZero hnormal
  change sn curvature (first - source) * ‖jacobi last‖ ≤
    sn curvature (last - source) * ‖jacobi first‖ at hweak
  change sn curvature (last - source) * sn 1 (first - source) <
    sn 1 (last - source) * sn curvature (first - source) at hmodelAngle
  have hscaledWeak := mul_le_mul_of_nonneg_left hweak hfirstOnePos.le
  have hscaledModel := mul_lt_mul_of_pos_right hmodelAngle hfirstNormPos
  nlinarith

set_option maxHeartbeats 3000000 in
theorem localStrictHingeJacobiInequality_of_pinching
    [RegularSpace M] [SigmaCompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    {source first last : ℝ} (hsourceFirst : source < first)
    (hfirstLast : first < last)
    (hlast : last < source + Real.pi / 2)
    (hwindow : last - source < Real.pi /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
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
      inner ℝ (jacobi time) (curveVelocity (I := I) curve time) = 0)
    (hfirstNonzero : jacobi first ≠ 0) :
    sn 1 (first - source) * ‖jacobi last‖ <
      sn 1 (last - source) * ‖jacobi first‖ := by
  apply localStrictHingeJacobiInequality
    (I := I) (M := M) hdim cov htor hmet hpinch curve jacobi
      hsourceFirst hfirstLast.le hlast hwindow hgeodesic hcurve hposition
      hvelocityParallel hvelocityUnit hjacobi hsourceZero hnormal hfirstNonzero
  exact modelSn_ratio_strict
    (one_lt_pinchingConstant (I := I) hdim cov htor hpinch)
    (sub_pos.mpr hsourceFirst) (sub_lt_sub_right hfirstLast source) hwindow

set_option maxHeartbeats 3000000 in
theorem localWeakHingeJacobiEqualityAt
    [RegularSpace M] [SigmaCompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    {source first current last : ℝ} (hsourceFirst : source < first)
    (hfirstCurrent : first ≤ current) (hcurrentLast : current ≤ last)
    (hlast : last < source + Real.pi / 2)
    (hwindow : last - source < Real.pi /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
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
      inner ℝ (jacobi time) (curveVelocity (I := I) curve time) = 0)
    (hequality :
      sn (pinchingConstant (I := I) hdim cov htor) (first - source) *
          ‖jacobi last‖ =
        sn (pinchingConstant (I := I) hdim cov htor) (last - source) *
          ‖jacobi first‖) :
    sn (pinchingConstant (I := I) hdim cov htor) (first - source) *
          ‖jacobi current‖ =
        sn (pinchingConstant (I := I) hdim cov htor) (current - source) *
          ‖jacobi first‖ ∧
      sn (pinchingConstant (I := I) hdim cov htor) (current - source) *
          ‖jacobi last‖ =
        sn (pinchingConstant (I := I) hdim cov htor) (last - source) *
          ‖jacobi current‖ := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hsourceCurrent : source < current := hsourceFirst.trans_le hfirstCurrent
  have hsourceLast : source < last := hsourceCurrent.trans_le hcurrentLast
  have hcurrentWindow : current - source < Real.pi / Real.sqrt curvature :=
    (sub_le_sub_right hcurrentLast source).trans_lt hwindow
  have hfirstWindow : first - source < Real.pi / Real.sqrt curvature :=
    (sub_le_sub_right (hfirstCurrent.trans hcurrentLast) source).trans_lt hwindow
  have hfirstPos : 0 < sn curvature (first - source) :=
    sn_pos hcurvature (sub_pos.mpr hsourceFirst) hfirstWindow
  have hcurrentPos : 0 < sn curvature (current - source) :=
    sn_pos hcurvature (sub_pos.mpr hsourceCurrent) hcurrentWindow
  have hlastPos : 0 < sn curvature (last - source) :=
    sn_pos hcurvature (sub_pos.mpr hsourceLast) hwindow
  have hfirstToCurrent := localWeakHingeJacobiInequality
    (I := I) (M := M) hdim cov htor hmet hpinch curve jacobi
      hsourceFirst hfirstCurrent (hcurrentLast.trans_lt hlast) hcurrentWindow
      hgeodesic hcurve hposition hvelocityParallel hvelocityUnit hjacobi
      hsourceZero (fun time htime => hnormal time
        ⟨htime.1, htime.2.trans hcurrentLast⟩)
  have hcurrentToLast := localWeakHingeJacobiInequality
    (I := I) (M := M) hdim cov htor hmet hpinch curve jacobi
      hsourceCurrent hcurrentLast hlast hwindow hgeodesic hcurve hposition
      hvelocityParallel hvelocityUnit hjacobi hsourceZero hnormal
  change
    sn curvature (first - source) * ‖jacobi current‖ =
        sn curvature (current - source) * ‖jacobi first‖ ∧
      sn curvature (current - source) * ‖jacobi last‖ =
        sn curvature (last - source) * ‖jacobi current‖
  change
    sn curvature (first - source) * ‖jacobi last‖ =
      sn curvature (last - source) * ‖jacobi first‖ at hequality
  change
    sn curvature (first - source) * ‖jacobi current‖ ≤
      sn curvature (current - source) * ‖jacobi first‖ at hfirstToCurrent
  change
    sn curvature (current - source) * ‖jacobi last‖ ≤
      sn curvature (last - source) * ‖jacobi current‖ at hcurrentToLast
  have hscaledCurrent := mul_le_mul_of_nonneg_left hcurrentToLast hfirstPos.le
  have hscaledFirst := mul_le_mul_of_nonneg_left hfirstToCurrent hlastPos.le
  constructor <;> nlinarith

set_option maxHeartbeats 3000000 in
theorem localStrictHingeJacobiInequality_of_strictSlice
    [RegularSpace M] [SigmaCompactSpace M] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (curve : ℝ → M) (jacobi : FieldAlong (I := I) curve)
    {source first current last : ℝ} (hsourceFirst : source < first)
    (hfirstCurrent : first ≤ current) (hcurrentLast : current ≤ last)
    (hlast : last < source + Real.pi / 2)
    (hwindow : last - source < Real.pi /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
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
      inner ℝ (jacobi time) (curveVelocity (I := I) curve time) = 0)
    (hstrictSlice :
      sn (pinchingConstant (I := I) hdim cov htor) (first - source) *
          ‖jacobi current‖ <
        sn (pinchingConstant (I := I) hdim cov htor) (current - source) *
          ‖jacobi first‖) :
    sn (pinchingConstant (I := I) hdim cov htor) (first - source) *
        ‖jacobi last‖ <
      sn (pinchingConstant (I := I) hdim cov htor) (last - source) *
        ‖jacobi first‖ := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hsourceCurrent : source < current := hsourceFirst.trans_le hfirstCurrent
  have hsourceLast : source < last := hsourceCurrent.trans_le hcurrentLast
  have hcurrentWindow : current - source < Real.pi / Real.sqrt curvature :=
    (sub_le_sub_right hcurrentLast source).trans_lt hwindow
  have hfirstWindow : first - source < Real.pi / Real.sqrt curvature :=
    (sub_le_sub_right (hfirstCurrent.trans hcurrentLast) source).trans_lt hwindow
  have hfirstPos : 0 < sn curvature (first - source) :=
    sn_pos hcurvature (sub_pos.mpr hsourceFirst) hfirstWindow
  have hcurrentPos : 0 < sn curvature (current - source) :=
    sn_pos hcurvature (sub_pos.mpr hsourceCurrent) hcurrentWindow
  have hlastPos : 0 < sn curvature (last - source) :=
    sn_pos hcurvature (sub_pos.mpr hsourceLast) hwindow
  have hcurrentToLast := localWeakHingeJacobiInequality
    (I := I) (M := M) hdim cov htor hmet hpinch curve jacobi
      hsourceCurrent hcurrentLast hlast hwindow hgeodesic hcurve hposition
      hvelocityParallel hvelocityUnit hjacobi hsourceZero hnormal
  change
    sn curvature (first - source) * ‖jacobi current‖ <
      sn curvature (current - source) * ‖jacobi first‖ at hstrictSlice
  change
    sn curvature (current - source) * ‖jacobi last‖ ≤
      sn curvature (last - source) * ‖jacobi current‖ at hcurrentToLast
  change
    sn curvature (first - source) * ‖jacobi last‖ <
      sn curvature (last - source) * ‖jacobi first‖
  have hscaledCurrent := mul_le_mul_of_nonneg_left hcurrentToLast hfirstPos.le
  have hscaledStrict := mul_lt_mul_of_pos_left hstrictSlice hlastPos
  nlinarith

section ConvexSubdivision

structure CompatibleLocalHingePiece
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless]
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature : ℝ) (firstPoint lastPoint : N)
    (modelFirst modelLast : ModelPolarAmbient V) where
  vertex : N
  firstDirection : TangentSpace I vertex
  lastDirection : TangentSpace I vertex
  firstRadius : ℝ
  lastRadius : ℝ
  first_unit : ‖firstDirection‖ = 1
  last_unit : ‖lastDirection‖ = 1
  first_positive : 0 < firstRadius
  last_positive : 0 < lastRadius
  first_bound : firstRadius < Real.pi / 2 / Real.sqrt curvature
  last_bound : lastRadius < Real.pi / 2 / Real.sqrt curvature
  first_endpoint : expMap (I := I) (M := N) vertex
    (firstRadius • firstDirection) = firstPoint
  last_endpoint : expMap (I := I) (M := N) vertex
    (lastRadius • lastDirection) = lastPoint
  model_compatible : modelHingeDistance curvature firstRadius lastRadius
    firstDirection lastDirection = modelSphereDistance curvature modelFirst modelLast

namespace CompatibleLocalHingePiece

set_option maxHeartbeats 7000000 in
theorem distance_le_pinching
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [RegularSpace N] [SigmaCompactSpace N]
    [Nonempty N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {firstPoint lastPoint : N} {modelFirst modelLast : ModelPolarAmbient V}
    (piece : CompatibleLocalHingePiece (I := I)
      (pinchingConstant (I := I) hdim cov htor)
      firstPoint lastPoint modelFirst modelLast) :
    dist firstPoint lastPoint ≤
      modelSphereDistance (pinchingConstant (I := I) hdim cov htor)
        modelFirst modelLast := by
  have hlocal := localWeakHingeDistanceInequality hdim cov htor hmet hpinch
    piece.vertex piece.firstDirection piece.lastDirection piece.firstRadius
      piece.lastRadius piece.first_unit piece.last_unit piece.first_positive
      piece.last_positive piece.first_bound piece.last_bound
  rw [piece.first_endpoint, piece.last_endpoint] at hlocal
  exact hlocal.trans_eq piece.model_compatible

set_option maxHeartbeats 7000000 in
theorem distance_le_unit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [RegularSpace N] [SigmaCompactSpace N]
    [Nonempty N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {firstPoint lastPoint : N} {modelFirst modelLast : ModelPolarAmbient V}
    (piece : CompatibleLocalHingePiece (I := I) 1
      firstPoint lastPoint modelFirst modelLast) :
    dist firstPoint lastPoint ≤ modelSphereDistance 1 modelFirst modelLast := by
  have hlocal := localWeakHingeDistanceInequality_unitModel hdim cov htor hmet hpinch
    piece.vertex piece.firstDirection piece.lastDirection piece.firstRadius
      piece.lastRadius piece.first_unit piece.last_unit piece.first_positive
      piece.last_positive
      (by simpa only [Real.sqrt_one, div_one] using piece.first_bound)
      (by simpa only [Real.sqrt_one, div_one] using piece.last_bound)
  rw [piece.first_endpoint, piece.last_endpoint] at hlocal
  exact hlocal.trans_eq piece.model_compatible

set_option maxHeartbeats 7000000 in
theorem distance_lt_unit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [RegularSpace N] [SigmaCompactSpace N]
    [Nonempty N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {firstPoint lastPoint : N} {modelFirst modelLast : ModelPolarAmbient V}
    (piece : CompatibleLocalHingePiece (I := I) 1
      firstPoint lastPoint modelFirst modelLast)
    (hfirstNeLast : piece.firstDirection ≠ piece.lastDirection)
    (hfirstNeNegLast : piece.firstDirection ≠ -piece.lastDirection) :
    dist firstPoint lastPoint < modelSphereDistance 1 modelFirst modelLast := by
  have hlocal := localStrictHingeDistanceInequality hdim cov htor hmet hpinch
    piece.vertex piece.firstDirection piece.lastDirection piece.firstRadius
      piece.lastRadius piece.first_unit piece.last_unit hfirstNeLast hfirstNeNegLast
      piece.first_positive piece.last_positive
      (by simpa only [Real.sqrt_one, div_one] using piece.first_bound)
      (by simpa only [Real.sqrt_one, div_one] using piece.last_bound)
  rw [piece.first_endpoint, piece.last_endpoint] at hlocal
  exact hlocal.trans_eq piece.model_compatible

end CompatibleLocalHingePiece

theorem dist_chain_le_sum
    {N : Type*} [PseudoMetricSpace N] (points : ℕ → N) (count : ℕ) :
    dist (points 0) (points count) ≤
      ∑ index ∈ Finset.range count, dist (points index) (points (index + 1)) := by
  induction count with
  | zero => simp
  | succ count induction =>
      calc
        dist (points 0) (points (count + 1)) ≤
            dist (points 0) (points count) + dist (points count) (points (count + 1)) :=
          dist_triangle _ _ _
        _ ≤ (∑ index ∈ Finset.range count,
              dist (points index) (points (index + 1))) +
              dist (points count) (points (count + 1)) :=
          add_le_add induction (le_refl _)
        _ = ∑ index ∈ Finset.range (count + 1),
              dist (points index) (points (index + 1)) := by
          rw [Finset.sum_range_succ]

theorem modelSphereDistance_sum_sphericalInterpolation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature : ℝ) (first last : ModelPolarAmbient V)
    {angle : ℝ} (hanglePositive : 0 < angle) (hanglePi : angle < Real.pi)
    (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1)
    (hinner : inner ℝ first last = Real.cos angle)
    (times : ℕ → ℝ) (count : ℕ)
    (htimes : ∀ index, index ≤ count → times index ∈ Icc 0 angle)
    (hadjacent : ∀ index, index < count → times index ≤ times (index + 1))
    (htimeZero : times 0 = 0) (htimeLast : times count = angle) :
    (∑ index ∈ Finset.range count,
      modelSphereDistance curvature
        (sphericalInterpolation first last angle (times index))
        (sphericalInterpolation first last angle (times (index + 1)))) =
      modelSphereDistance curvature first last := by
  have hpieces : ∀ index ∈ Finset.range count,
      modelSphereDistance curvature
          (sphericalInterpolation first last angle (times index))
          (sphericalInterpolation first last angle (times (index + 1))) =
        (times (index + 1) - times index) / Real.sqrt curvature := by
    intro index hindex
    have hindexLt : index < count := Finset.mem_range.mp hindex
    have hnextLe : index + 1 ≤ count := hindexLt
    exact modelSphereDistance_sphericalInterpolation curvature first last
      hanglePositive hanglePi hfirst hlast hinner
      (sub_nonneg.mpr (hadjacent index hindexLt))
      (by
        have hnext := htimes (index + 1) hnextLe
        have hcurrent := htimes index hindexLt.le
        exact (by linarith [hnext.2, hcurrent.1, hanglePi.le]))
  calc
    (∑ index ∈ Finset.range count,
      modelSphereDistance curvature
        (sphericalInterpolation first last angle (times index))
        (sphericalInterpolation first last angle (times (index + 1)))) =
        ∑ index ∈ Finset.range count,
          (times (index + 1) - times index) / Real.sqrt curvature :=
      Finset.sum_congr rfl hpieces
    _ = (times count - times 0) / Real.sqrt curvature := by
      rw [← Finset.sum_div, Finset.sum_range_sub]
    _ = angle / Real.sqrt curvature := by rw [htimeZero, htimeLast, sub_zero]
    _ = modelSphereDistance curvature first last := by
      rw [modelSphereDistance, hinner,
        Real.arccos_cos hanglePositive.le hanglePi.le]

theorem globalWeakComparison_of_modelChain
    {N : Type*} [PseudoMetricSpace N]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature : ℝ) (first last : ModelPolarAmbient V)
    {angle : ℝ} (hanglePositive : 0 < angle) (hanglePi : angle < Real.pi)
    (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1)
    (hinner : inner ℝ first last = Real.cos angle)
    (actual : ℕ → N) (times : ℕ → ℝ) (count : ℕ)
    (htimes : ∀ index, index ≤ count → times index ∈ Icc 0 angle)
    (hadjacent : ∀ index, index < count → times index ≤ times (index + 1))
    (htimeZero : times 0 = 0) (htimeLast : times count = angle)
    (hlocal : ∀ index, index < count →
      dist (actual index) (actual (index + 1)) ≤
        modelSphereDistance curvature
          (sphericalInterpolation first last angle (times index))
          (sphericalInterpolation first last angle (times (index + 1)))) :
    dist (actual 0) (actual count) ≤ modelSphereDistance curvature first last := by
  calc
    dist (actual 0) (actual count) ≤
        ∑ index ∈ Finset.range count,
          dist (actual index) (actual (index + 1)) :=
      dist_chain_le_sum actual count
    _ ≤ ∑ index ∈ Finset.range count,
        modelSphereDistance curvature
          (sphericalInterpolation first last angle (times index))
          (sphericalInterpolation first last angle (times (index + 1))) := by
      apply Finset.sum_le_sum
      intro index hindex
      exact hlocal index (Finset.mem_range.mp hindex)
    _ = modelSphereDistance curvature first last :=
      modelSphereDistance_sum_sphericalInterpolation curvature first last
        hanglePositive hanglePi hfirst hlast hinner times count htimes hadjacent
          htimeZero htimeLast

theorem globalStrictComparison_of_modelChain
    {N : Type*} [PseudoMetricSpace N]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature : ℝ) (first last : ModelPolarAmbient V)
    {angle : ℝ} (hanglePositive : 0 < angle) (hanglePi : angle < Real.pi)
    (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1)
    (hinner : inner ℝ first last = Real.cos angle)
    (actual : ℕ → N) (times : ℕ → ℝ) (count strictIndex : ℕ)
    (htimes : ∀ index, index ≤ count → times index ∈ Icc 0 angle)
    (hadjacent : ∀ index, index < count → times index ≤ times (index + 1))
    (htimeZero : times 0 = 0) (htimeLast : times count = angle)
    (hlocal : ∀ index, index < count →
      dist (actual index) (actual (index + 1)) ≤
        modelSphereDistance curvature
          (sphericalInterpolation first last angle (times index))
          (sphericalInterpolation first last angle (times (index + 1))))
    (hstrictIndex : strictIndex < count)
    (hstrict : dist (actual strictIndex) (actual (strictIndex + 1)) <
      modelSphereDistance curvature
        (sphericalInterpolation first last angle (times strictIndex))
        (sphericalInterpolation first last angle (times (strictIndex + 1)))) :
    dist (actual 0) (actual count) < modelSphereDistance curvature first last := by
  apply lt_of_le_of_lt (dist_chain_le_sum actual count)
  apply (Finset.sum_lt_sum (fun index hindex =>
    hlocal index (Finset.mem_range.mp hindex))
      ⟨strictIndex, Finset.mem_range.mpr hstrictIndex, hstrict⟩).trans_eq
  exact modelSphereDistance_sum_sphericalInterpolation curvature first last
    hanglePositive hanglePi hfirst hlast hinner times count htimes hadjacent
      htimeZero htimeLast

set_option maxHeartbeats 7000000 in
theorem globalWeakToponogov_of_compatibleModelChain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [RegularSpace N] [SigmaCompactSpace N]
    [Nonempty N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (first last : ModelPolarAmbient V)
    {angle : ℝ} (hanglePositive : 0 < angle) (hanglePi : angle < Real.pi)
    (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1)
    (hinner : inner ℝ first last = Real.cos angle)
    (actual : ℕ → N) (times : ℕ → ℝ) (count : ℕ)
    (htimes : ∀ index, index ≤ count → times index ∈ Icc 0 angle)
    (hadjacent : ∀ index, index < count → times index ≤ times (index + 1))
    (htimeZero : times 0 = 0) (htimeLast : times count = angle)
    (pieces : ∀ index, index < count →
      CompatibleLocalHingePiece (I := I)
        (pinchingConstant (I := I) hdim cov htor)
        (actual index) (actual (index + 1))
        (sphericalInterpolation first last angle (times index))
        (sphericalInterpolation first last angle (times (index + 1)))) :
    dist (actual 0) (actual count) ≤
      modelSphereDistance (pinchingConstant (I := I) hdim cov htor) first last := by
  apply globalWeakComparison_of_modelChain
    (pinchingConstant (I := I) hdim cov htor) first last hanglePositive hanglePi
      hfirst hlast hinner actual times count htimes hadjacent htimeZero htimeLast
  intro index hindex
  exact CompatibleLocalHingePiece.distance_le_pinching hdim cov htor hmet hpinch
    (pieces index hindex)

set_option maxHeartbeats 7000000 in
theorem globalStrictToponogov_of_compatibleModelChain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [RegularSpace N] [SigmaCompactSpace N]
    [Nonempty N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (first last : ModelPolarAmbient V)
    {angle : ℝ} (hanglePositive : 0 < angle) (hanglePi : angle < Real.pi)
    (hfirst : ‖first‖ = 1) (hlast : ‖last‖ = 1)
    (hinner : inner ℝ first last = Real.cos angle)
    (actual : ℕ → N) (times : ℕ → ℝ) (count strictIndex : ℕ)
    (htimes : ∀ index, index ≤ count → times index ∈ Icc 0 angle)
    (hadjacent : ∀ index, index < count → times index ≤ times (index + 1))
    (htimeZero : times 0 = 0) (htimeLast : times count = angle)
    (pieces : ∀ index, index < count →
      CompatibleLocalHingePiece (I := I) 1
        (actual index) (actual (index + 1))
        (sphericalInterpolation first last angle (times index))
        (sphericalInterpolation first last angle (times (index + 1))))
    (hstrictIndex : strictIndex < count)
    (hfirstNeLast : (pieces strictIndex hstrictIndex).firstDirection ≠
      (pieces strictIndex hstrictIndex).lastDirection)
    (hfirstNeNegLast : (pieces strictIndex hstrictIndex).firstDirection ≠
      -(pieces strictIndex hstrictIndex).lastDirection) :
    dist (actual 0) (actual count) < modelSphereDistance 1 first last := by
  apply globalStrictComparison_of_modelChain 1 first last hanglePositive hanglePi
    hfirst hlast hinner actual times count strictIndex htimes hadjacent htimeZero
      htimeLast
  · intro index hindex
    exact CompatibleLocalHingePiece.distance_le_unit hdim cov htor hmet hpinch
      (pieces index hindex)
  · exact hstrictIndex
  · exact CompatibleLocalHingePiece.distance_lt_unit hdim cov htor hmet hpinch
      (pieces strictIndex hstrictIndex) hfirstNeLast hfirstNeNegLast

structure FixedAmbientCompatibleModelChain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature : ℝ) (firstPoint lastPoint : N)
    (first last : ModelPolarAmbient V) (angle : ℝ) where
  count : ℕ
  count_pos : 0 < count
  actual : ℕ → N
  times : ℕ → ℝ
  angle_positive : 0 < angle
  angle_lt_pi : angle < Real.pi
  first_unit : ‖first‖ = 1
  last_unit : ‖last‖ = 1
  inner_eq : inner ℝ first last = Real.cos angle
  times_mem : ∀ index, index ≤ count → times index ∈ Icc 0 angle
  times_mono : ∀ index, index < count → times index ≤ times (index + 1)
  time_zero : times 0 = 0
  time_last : times count = angle
  actual_zero : actual 0 = firstPoint
  actual_last : actual count = lastPoint
  pieces : ∀ index, index < count →
    CompatibleLocalHingePiece (I := I) curvature
      (actual index) (actual (index + 1))
      (sphericalInterpolation first last angle (times index))
      (sphericalInterpolation first last angle (times (index + 1)))

set_option maxHeartbeats 7000000 in
theorem FixedAmbientCompatibleModelChain.distance_le_pinching
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [RegularSpace N] [SigmaCompactSpace N]
    [Nonempty N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {firstPoint lastPoint : N} {first last : ModelPolarAmbient V} {angle : ℝ}
    (chain : FixedAmbientCompatibleModelChain (I := I)
      (pinchingConstant (I := I) hdim cov htor)
      firstPoint lastPoint first last angle) :
    dist firstPoint lastPoint ≤
      modelSphereDistance (pinchingConstant (I := I) hdim cov htor) first last := by
  have hcomparison := globalWeakToponogov_of_compatibleModelChain
    (I := I) hdim cov htor hmet hpinch first last chain.angle_positive
      chain.angle_lt_pi chain.first_unit chain.last_unit chain.inner_eq chain.actual
      chain.times chain.count chain.times_mem chain.times_mono chain.time_zero
      chain.time_last chain.pieces
  rw [chain.actual_zero, chain.actual_last] at hcomparison
  exact hcomparison

set_option maxHeartbeats 7000000 in
theorem positiveAngleGlobalWeakHingeComparison_of_fixedAmbientChains
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [RegularSpace N] [SigmaCompactSpace N]
    [Nonempty N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (hchains : ∀ (vertex firstPoint lastPoint : N)
      (first last : TangentSpace I vertex),
      ‖first‖ = 1 → ‖last‖ = 1 →
      expMap (I := I) (M := N) vertex
          ((dist vertex firstPoint) • first) = firstPoint →
      expMap (I := I) (M := N) vertex
          ((dist vertex lastPoint) • last) = lastPoint →
      0 < dist vertex firstPoint → 0 < dist vertex lastPoint →
      0 < modelHingeAngle (pinchingConstant (I := I) hdim cov htor)
          (dist vertex firstPoint) (dist vertex lastPoint) first last →
      modelHingeAngle (pinchingConstant (I := I) hdim cov htor)
          (dist vertex firstPoint) (dist vertex lastPoint) first last < Real.pi →
      Nonempty (FixedAmbientCompatibleModelChain (I := I)
        (pinchingConstant (I := I) hdim cov htor) firstPoint lastPoint
        (modelPolarPoint (pinchingConstant (I := I) hdim cov htor)
          (dist vertex firstPoint) first)
        (modelPolarPoint (pinchingConstant (I := I) hdim cov htor)
          (dist vertex lastPoint) last)
        (modelHingeAngle (pinchingConstant (I := I) hdim cov htor)
          (dist vertex firstPoint) (dist vertex lastPoint) first last))) :
    PositiveAngleGlobalWeakHingeComparison (I := I) (N := N)
      (pinchingConstant (I := I) hdim cov htor) := by
  intro vertex firstPoint lastPoint first last hfirstUnit hlastUnit
    hfirstEndpoint hlastEndpoint hfirstPositive hlastPositive hanglePositive hanglePi
  let chain := Classical.choice (hchains vertex firstPoint lastPoint first last
    hfirstUnit hlastUnit hfirstEndpoint hlastEndpoint hfirstPositive hlastPositive
      hanglePositive hanglePi)
  have hcomparison := chain.distance_le_pinching hdim cov htor hmet hpinch
  exact hcomparison

noncomputable def subdivisionComparisonRatio
    (model actual : ℕ → ℝ) (index : ℕ) : ℝ :=
  actual index / model index

theorem subdivisionComparison_ratio_antitone
    (model actual : ℕ → ℝ) (hmodel : ∀ index, 0 < model index)
    (hadjacent : ∀ index,
      model index * actual (index + 1) ≤ model (index + 1) * actual index) :
    Antitone (subdivisionComparisonRatio model actual) := by
  apply antitone_nat_of_succ_le
  intro index
  unfold subdivisionComparisonRatio
  apply (div_le_div_iff₀ (hmodel (index + 1)) (hmodel index)).2
  simpa only [mul_comm] using hadjacent index

theorem globalWeakComparison_of_subdivision
    (model actual : ℕ → ℝ) (hmodel : ∀ index, 0 < model index)
    (hadjacent : ∀ index,
      model index * actual (index + 1) ≤ model (index + 1) * actual index)
    {first last : ℕ} (hfirstLast : first ≤ last) :
    model first * actual last ≤ model last * actual first := by
  have hratio :=
    (subdivisionComparison_ratio_antitone model actual hmodel hadjacent) hfirstLast
  unfold subdivisionComparisonRatio at hratio
  have hcross := (div_le_div_iff₀ (hmodel last) (hmodel first)).mp hratio
  simpa only [mul_comm] using hcross

theorem globalStrictComparison_of_strictPiece
    (model actual : ℕ → ℝ) (hmodel : ∀ index, 0 < model index)
    (hadjacent : ∀ index,
      model index * actual (index + 1) ≤ model (index + 1) * actual index)
    {first strictIndex last : ℕ} (hfirstStrict : first ≤ strictIndex)
    (hstrictLast : strictIndex + 1 ≤ last)
    (hstrict : model strictIndex * actual (strictIndex + 1) <
      model (strictIndex + 1) * actual strictIndex) :
    model first * actual last < model last * actual first := by
  have hanti := subdivisionComparison_ratio_antitone model actual hmodel hadjacent
  have hleft := hanti hfirstStrict
  have hright := hanti hstrictLast
  have hmiddle : subdivisionComparisonRatio model actual (strictIndex + 1) <
      subdivisionComparisonRatio model actual strictIndex := by
    unfold subdivisionComparisonRatio
    apply (div_lt_div_iff₀ (hmodel (strictIndex + 1)) (hmodel strictIndex)).2
    simpa only [mul_comm] using hstrict
  have hratio : subdivisionComparisonRatio model actual last <
      subdivisionComparisonRatio model actual first :=
    hright.trans_lt (hmiddle.trans_le hleft)
  unfold subdivisionComparisonRatio at hratio
  have hcross := (div_lt_div_iff₀ (hmodel last) (hmodel first)).mp hratio
  simpa only [mul_comm] using hcross

variable
  {N : Type*} [MetricSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [Nonempty N]
  [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
  [IsRiemannianManifold I N]

omit [CompleteSpace E] in
theorem nontrivial_of_positive_manifold_finrank
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [T2Space X] [CompactSpace X] [Nonempty X]
    [Bundle.RiemannianBundle (fun x : X => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : X => TangentSpace I x)]
    (hdim : 0 < Module.finrank ℝ E) : Nontrivial X := by
  let p : X := Classical.choice inferInstance
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).injective
  have htangentDim : 0 < Module.finrank ℝ (TangentSpace I p) := by
    rw [(Submission.GeodesicODE.tangentToModelLinearEquiv I p).finrank_eq]
    exact hdim
  letI : Nontrivial (TangentSpace I p) := Module.finrank_pos_iff.mp htangentDim
  obtain ⟨velocity, hvelocity⟩ := exists_norm_eq (TangentSpace I p) zero_le_one
  let package := Classical.choice
    (Submission.NormalNeighborhood.exp_local_equiv_two I X p)
  obtain ⟨radius, hradius, hball⟩ :=
    localExpMap_source_contains_ball (I := I) (M := X) package
  let tangent : TangentSpace I p := (radius / 2) • velocity
  have htangentNorm : ‖tangent‖ = radius / 2 := by
    dsimp only [tangent]
    rw [norm_smul, hvelocity, mul_one, Real.norm_eq_abs, abs_of_pos]
    positivity
  have htangentNe : tangent ≠ 0 := by
    intro h
    have := congrArg norm h
    rw [htangentNorm, norm_zero] at this
    linarith
  have htangentBall : tangent ∈ Metric.ball (0 : TangentSpace I p) radius := by
    rw [Metric.mem_ball, dist_zero_right, htangentNorm]
    linarith
  have hzeroSource := zero_mem_localExpMap_source (I := I) (M := X) package
  have htangentSource := hball htangentBall
  have hinjective := expMap_injectiveOn_localExpMap_source
    (I := I) (M := X) package
  have hendpointNe : expMap (I := I) (M := X) p tangent ≠ p := by
    intro hendpoint
    have heq : expMap (I := I) (M := X) p tangent =
        expMap (I := I) (M := X) p 0 := by
      rw [expMap_zero]
      exact hendpoint
    exact htangentNe (hinjective htangentSource hzeroSource heq)
  exact ⟨expMap (I := I) (M := X) p tangent, p, hendpointNe⟩

omit [CompleteSpace E] in
theorem perfectSpace_of_connected_positive_manifold_finrank
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [T2Space X] [CompactSpace X] [Nonempty X] [ConnectedSpace X]
    [Bundle.RiemannianBundle (fun x : X => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : X => TangentSpace I x)]
    (hdim : 0 < Module.finrank ℝ E) : PerfectSpace X := by
  letI : Nontrivial X := nontrivial_of_positive_manifold_finrank
    (I := I) hdim
  infer_instance

theorem exists_uniform_bounded_punctured_ball_cover
    {X : Type*} [MetricSpace X] [CompactSpace X] [PerfectSpace X]
    (bound : ℝ) (hbound : 0 < bound) :
    ∃ δ > (0 : ℝ), ∀ x : X, ∃ center : X,
      Metric.ball x δ ⊆ Metric.ball center bound \ {center} := by
  have hcover : ∀ x : X, ∃ center : X,
      x ∈ Metric.ball center bound \ {center} := by
    intro x
    have hball : Metric.ball x bound ∈ 𝓝 x := Metric.ball_mem_nhds x hbound
    have hpunctured : Metric.ball x bound ∩ {x}ᶜ ∈ 𝓝[≠] x := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Metric.ball x bound, hball, subset_rfl⟩
    obtain ⟨center, hcenterBall, hcenterNe⟩ :=
      Filter.nonempty_of_mem hpunctured
    refine ⟨center, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_comm]
      exact hcenterBall
    · intro hx
      apply hcenterNe
      simp only [mem_singleton_iff]
      exact hx.symm
  obtain ⟨δ, hδ, hδcover⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun center : X => Metric.isOpen_ball.sdiff isClosed_singleton)
    (by
      intro x _
      obtain ⟨center, hcenter⟩ := hcover x
      exact mem_iUnion.2 ⟨center, hcenter⟩)
  exact ⟨δ, hδ, fun x => hδcover x (mem_univ x)⟩

set_option maxHeartbeats 2000000 in
theorem exists_finite_bounded_nondegenerate_subdivision
    {X : Type*} [MetricSpace X] [CompactSpace X] [PerfectSpace X]
    {p q : X} {curve : ℝ → X} (hcurve : IsMetricSegment p q curve)
    (hpq : p ≠ q) (bound : ℝ) (hbound : 0 < bound) :
    ∃ count : ℕ, 0 < count ∧ ∀ index : Fin count,
      ∃ center : X,
        ∀ time ∈ Icc ((index : ℝ) / count) (((index : ℕ) + 1 : ℝ) / count),
          curve time ∈ Metric.ball center bound \ {center} := by
  obtain ⟨delta, hdelta, hcover⟩ :=
    exists_uniform_bounded_punctured_ball_cover (X := X) bound hbound
  have hdistance : 0 < dist p q := dist_pos.mpr hpq
  obtain ⟨count, hcount⟩ := exists_nat_gt (dist p q / delta)
  have hcountPos : 0 < count := by
    have : (0 : ℝ) < count := (div_nonneg dist_nonneg hdelta.le).trans_lt hcount
    exact_mod_cast this
  have hcountReal : (0 : ℝ) < count := by exact_mod_cast hcountPos
  have hmesh : (1 / (count : ℝ)) * dist p q < delta := by
    calc
      (1 / (count : ℝ)) * dist p q = dist p q / count := by ring
      _ < delta := (div_lt_iff₀ hcountReal).2 (by
        simpa only [mul_comm] using (div_lt_iff₀ hdelta).mp hcount)
  refine ⟨count, hcountPos, ?_⟩
  intro index
  let first : ℝ := (index : ℝ) / count
  let last : ℝ := ((index : ℕ) + 1 : ℝ) / count
  have hindex : (index : ℕ) < count := index.isLt
  have hfirstMem : first ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by positivity) hcountReal.le
    · apply (div_le_one hcountReal).2
      exact_mod_cast hindex.le
  have hlastMem : last ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by positivity) hcountReal.le
    · apply (div_le_one hcountReal).2
      exact_mod_cast hindex
  have hfirstLast : first < last := by
    apply (div_lt_div_iff_of_pos_right hcountReal).2
    exact_mod_cast Nat.lt_add_one (index : ℕ)
  have hshort : (last - first) * dist p q < delta := by
    have hstep : last - first = 1 / count := by
      dsimp only [first, last]
      field_simp
      ring
    rw [hstep]
    exact hmesh
  obtain ⟨center, hball⟩ := hcover (curve first)
  refine ⟨center, ?_⟩
  intro time htime
  apply hball
  rw [Metric.mem_ball, hcurve.dist_eq time
    ⟨hfirstMem.1.trans htime.1, htime.2.trans hlastMem.2⟩ first hfirstMem]
  rw [abs_of_nonpos (sub_nonpos.mpr htime.1), neg_sub]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_right htime.2 first)
    hdistance.le).trans_lt hshort

set_option maxHeartbeats 2000000 in
omit [CompleteSpace E] [T2Space N] [Nonempty N] in
theorem exists_finite_stronglyConvex_subdivision
    {p q : N} {curve : ℝ → N} (hcurve : IsMetricSegment p q curve)
    (hpq : p ≠ q) :
    ∃ count : ℕ, 0 < count ∧ ∀ index : Fin count,
      ∃ center : N,
        (∀ time ∈ Icc ((index : ℝ) / count) (((index : ℕ) + 1 : ℝ) / count),
          curve time ∈ metricRadialSet (I := I) center) ∧
        ∀ time ∈ Icc ((index : ℝ) / count) (((index : ℕ) + 1 : ℝ) / count),
          curve time =
            ((minimizingNormalPackage (I := I) center).radialOrbit
              (curve ((index : ℝ) / count))
              (curve (((index : ℕ) + 1 : ℝ) / count))
              ((minimizingCoordinatePackage (I := I) center).time *
                (time - (index : ℝ) / count) /
                  ((((index : ℕ) + 1 : ℝ) / count) - (index : ℝ) / count))).1 := by
  obtain ⟨delta, hdelta, hcover⟩ :=
    exists_uniform_metric_radial_cover (I := I) (M := N)
  have hdistance : 0 < dist p q := dist_pos.mpr hpq
  obtain ⟨count, hcount⟩ := exists_nat_gt (dist p q / delta)
  have hcountPos : 0 < count := by
    have : (0 : ℝ) < count := (div_nonneg dist_nonneg hdelta.le).trans_lt hcount
    exact_mod_cast this
  have hcountReal : (0 : ℝ) < count := by exact_mod_cast hcountPos
  have hmesh : (1 / (count : ℝ)) * dist p q < delta := by
    calc
      (1 / (count : ℝ)) * dist p q = dist p q / count := by ring
      _ < delta := (div_lt_iff₀ hcountReal).2 (by
        simpa only [mul_comm] using (div_lt_iff₀ hdelta).mp hcount)
  refine ⟨count, hcountPos, ?_⟩
  intro index
  let first : ℝ := (index : ℝ) / count
  let last : ℝ := ((index : ℕ) + 1 : ℝ) / count
  have hindex : (index : ℕ) < count := index.isLt
  have hfirstMem : first ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by positivity) hcountReal.le
    · apply (div_le_one hcountReal).2
      exact_mod_cast hindex.le
  have hlastMem : last ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by positivity) hcountReal.le
    · apply (div_le_one hcountReal).2
      exact_mod_cast hindex
  have hfirstLast : first < last := by
    apply (div_lt_div_iff_of_pos_right hcountReal).2
    exact_mod_cast Nat.lt_add_one (index : ℕ)
  have hshort : (last - first) * dist p q < delta := by
    have hstep : last - first = 1 / count := by
      dsimp only [first, last]
      field_simp
      ring
    rw [hstep]
    exact hmesh
  obtain ⟨center, hlocal, hradial⟩ := hcurve.radial_on_short_interval
    (I := I) hcover hfirstMem hlastMem hfirstLast hdistance hshort
  refine ⟨center, ?_, ?_⟩
  · simpa only [first, last] using hlocal
  · simpa only [first, last] using hradial

set_option maxHeartbeats 2000000 in
omit [CompleteSpace E] [T2Space N] [Nonempty N] in
theorem exists_finite_bounded_stronglyConvex_subdivision
    {p q : N} {curve : ℝ → N} (hcurve : IsMetricSegment p q curve)
    (hpq : p ≠ q) (bound : ℝ) (hbound : 0 < bound) :
    ∃ count : ℕ, 0 < count ∧ ∀ index : Fin count,
      ∃ center : N,
        (∀ time ∈ Icc ((index : ℝ) / count) (((index : ℕ) + 1 : ℝ) / count),
          curve time ∈ metricRadialSet (I := I) center ∩ Metric.ball center bound) ∧
        ∀ time ∈ Icc ((index : ℝ) / count) (((index : ℕ) + 1 : ℝ) / count),
          curve time =
            ((minimizingNormalPackage (I := I) center).radialOrbit
              (curve ((index : ℝ) / count))
              (curve (((index : ℕ) + 1 : ℝ) / count))
              ((minimizingCoordinatePackage (I := I) center).time *
                (time - (index : ℝ) / count) /
                  ((((index : ℕ) + 1 : ℝ) / count) - (index : ℝ) / count))).1 := by
  obtain ⟨delta, hdelta, hcover⟩ :=
    exists_uniform_bounded_metric_radial_cover (I := I) (M := N) bound hbound
  have hdistance : 0 < dist p q := dist_pos.mpr hpq
  obtain ⟨count, hcount⟩ := exists_nat_gt (dist p q / delta)
  have hcountPos : 0 < count := by
    have : (0 : ℝ) < count := (div_nonneg dist_nonneg hdelta.le).trans_lt hcount
    exact_mod_cast this
  have hcountReal : (0 : ℝ) < count := by exact_mod_cast hcountPos
  have hmesh : (1 / (count : ℝ)) * dist p q < delta := by
    calc
      (1 / (count : ℝ)) * dist p q = dist p q / count := by ring
      _ < delta := (div_lt_iff₀ hcountReal).2 (by
        simpa only [mul_comm] using (div_lt_iff₀ hdelta).mp hcount)
  refine ⟨count, hcountPos, ?_⟩
  intro index
  let first : ℝ := (index : ℝ) / count
  let last : ℝ := ((index : ℕ) + 1 : ℝ) / count
  have hindex : (index : ℕ) < count := index.isLt
  have hfirstMem : first ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by positivity) hcountReal.le
    · apply (div_le_one hcountReal).2
      exact_mod_cast hindex.le
  have hlastMem : last ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by positivity) hcountReal.le
    · apply (div_le_one hcountReal).2
      exact_mod_cast hindex
  have hfirstLast : first < last := by
    apply (div_lt_div_iff_of_pos_right hcountReal).2
    exact_mod_cast Nat.lt_add_one (index : ℕ)
  have hshort : (last - first) * dist p q < delta := by
    have hstep : last - first = 1 / count := by
      dsimp only [first, last]
      field_simp
      ring
    rw [hstep]
    exact hmesh
  obtain ⟨center, hlocal, hradial⟩ :=
    hcurve.radial_on_short_interval_bounded
      (I := I) hcover hfirstMem hlastMem hfirstLast hdistance hshort
  exact ⟨center, by simpa only [first, last] using hlocal,
    by simpa only [first, last] using hradial⟩

noncomputable def HasFiniteStronglyConvexSubdivision
    (curve : ℝ → N) : Prop :=
  ∃ count : ℕ, 0 < count ∧ ∀ index : Fin count,
    ∃ center : N,
      (∀ time ∈ Icc ((index : ℝ) / count) (((index : ℕ) + 1 : ℝ) / count),
        curve time ∈ metricRadialSet (I := I) center) ∧
      ∀ time ∈ Icc ((index : ℝ) / count) (((index : ℕ) + 1 : ℝ) / count),
        curve time =
          ((minimizingNormalPackage (I := I) center).radialOrbit
            (curve ((index : ℝ) / count))
            (curve (((index : ℕ) + 1 : ℝ) / count))
            ((minimizingCoordinatePackage (I := I) center).time *
              (time - (index : ℝ) / count) /
                ((((index : ℕ) + 1 : ℝ) / count) - (index : ℝ) / count))).1

noncomputable def HasFiniteBoundedStronglyConvexSubdivision
    (curve : ℝ → N) (bound : ℝ) : Prop :=
  ∃ count : ℕ, 0 < count ∧ ∀ index : Fin count,
    ∃ center : N,
      (∀ time ∈ Icc ((index : ℝ) / count) (((index : ℕ) + 1 : ℝ) / count),
        curve time ∈ metricRadialSet (I := I) center ∩ Metric.ball center bound) ∧
      ∀ time ∈ Icc ((index : ℝ) / count) (((index : ℕ) + 1 : ℝ) / count),
        curve time =
          ((minimizingNormalPackage (I := I) center).radialOrbit
            (curve ((index : ℝ) / count))
            (curve (((index : ℕ) + 1 : ℝ) / count))
            ((minimizingCoordinatePackage (I := I) center).time *
              (time - (index : ℝ) / count) /
                ((((index : ℕ) + 1 : ℝ) / count) - (index : ℝ) / count))).1

omit [CompleteSpace E] [T2Space N] [Nonempty N] in
theorem IsMetricSegment.hasFiniteStronglyConvexSubdivision
    {p q : N} {curve : ℝ → N} (hcurve : IsMetricSegment p q curve)
    (hpq : p ≠ q) :
    HasFiniteStronglyConvexSubdivision (I := I) curve := by
  simpa only [HasFiniteStronglyConvexSubdivision] using
    exists_finite_stronglyConvex_subdivision (I := I) hcurve hpq

omit [CompleteSpace E] [T2Space N] [Nonempty N] in
theorem IsMetricSegment.hasFiniteBoundedStronglyConvexSubdivision
    {p q : N} {curve : ℝ → N} (hcurve : IsMetricSegment p q curve)
    (hpq : p ≠ q) (bound : ℝ) (hbound : 0 < bound) :
    HasFiniteBoundedStronglyConvexSubdivision (I := I) curve bound := by
  simpa only [HasFiniteBoundedStronglyConvexSubdivision] using
    exists_finite_bounded_stronglyConvex_subdivision
      (I := I) hcurve hpq bound hbound

structure MinimizingMetricTriangle (first second third : N) where
  firstSecond : ℝ → N
  secondThird : ℝ → N
  thirdFirst : ℝ → N
  firstSecond_isMetricSegment : IsMetricSegment first second firstSecond
  secondThird_isMetricSegment : IsMetricSegment second third secondThird
  thirdFirst_isMetricSegment : IsMetricSegment third first thirdFirst

omit [CompleteSpace E] [T2Space N] [Nonempty N] in
include I in
theorem exists_minimizingMetricTriangle (first second third : N) :
    Nonempty (MinimizingMetricTriangle first second third) := by
  obtain ⟨firstSecond, hfirstSecond⟩ :=
    exists_global_metric_segment (I := I) first second
  obtain ⟨secondThird, hsecondThird⟩ :=
    exists_global_metric_segment (I := I) second third
  obtain ⟨thirdFirst, hthirdFirst⟩ :=
    exists_global_metric_segment (I := I) third first
  exact ⟨⟨firstSecond, secondThird, thirdFirst,
    hfirstSecond, hsecondThird, hthirdFirst⟩⟩

noncomputable def HasFiniteStronglyConvexTriangleSubdivision
    {first second third : N}
    (triangle : MinimizingMetricTriangle first second third) : Prop :=
  HasFiniteStronglyConvexSubdivision (I := I) triangle.firstSecond ∧
    HasFiniteStronglyConvexSubdivision (I := I) triangle.secondThird ∧
    HasFiniteStronglyConvexSubdivision (I := I) triangle.thirdFirst

noncomputable def HasFiniteBoundedStronglyConvexTriangleSubdivision
    {first second third : N}
    (triangle : MinimizingMetricTriangle first second third) (bound : ℝ) : Prop :=
  HasFiniteBoundedStronglyConvexSubdivision
      (I := I) triangle.firstSecond bound ∧
    HasFiniteBoundedStronglyConvexSubdivision
      (I := I) triangle.secondThird bound ∧
    HasFiniteBoundedStronglyConvexSubdivision
      (I := I) triangle.thirdFirst bound

omit [CompleteSpace E] [T2Space N] [Nonempty N] in
theorem MinimizingMetricTriangle.hasFiniteStronglyConvexTriangleSubdivision
    {first second third : N}
    (triangle : MinimizingMetricTriangle first second third)
    (hfirstSecond : first ≠ second) (hsecondThird : second ≠ third)
    (hthirdFirst : third ≠ first) :
    HasFiniteStronglyConvexTriangleSubdivision (I := I) triangle := by
  exact ⟨triangle.firstSecond_isMetricSegment.hasFiniteStronglyConvexSubdivision
      (I := I) hfirstSecond,
    triangle.secondThird_isMetricSegment.hasFiniteStronglyConvexSubdivision
      (I := I) hsecondThird,
    triangle.thirdFirst_isMetricSegment.hasFiniteStronglyConvexSubdivision
      (I := I) hthirdFirst⟩

omit [CompleteSpace E] [T2Space N] [Nonempty N] in
theorem MinimizingMetricTriangle.hasFiniteBoundedStronglyConvexTriangleSubdivision
    {first second third : N}
    (triangle : MinimizingMetricTriangle first second third)
    (hfirstSecond : first ≠ second) (hsecondThird : second ≠ third)
    (hthirdFirst : third ≠ first) (bound : ℝ) (hbound : 0 < bound) :
    HasFiniteBoundedStronglyConvexTriangleSubdivision
      (I := I) triangle bound := by
  exact ⟨
    triangle.firstSecond_isMetricSegment.hasFiniteBoundedStronglyConvexSubdivision
        (I := I) hfirstSecond bound hbound,
    triangle.secondThird_isMetricSegment.hasFiniteBoundedStronglyConvexSubdivision
        (I := I) hsecondThird bound hbound,
    triangle.thirdFirst_isMetricSegment.hasFiniteBoundedStronglyConvexSubdivision
        (I := I) hthirdFirst bound hbound⟩

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] [Nonempty N] in
theorem exists_compatibleLocalHingePiece_of_mem_punctured_ball
    {curvature bound : ℝ}
    (hboundModel : bound < Real.pi / 2 / Real.sqrt curvature)
    {firstPoint lastPoint center : N}
    (hfirst : firstPoint ∈ Metric.ball center bound \ {center})
    (hlast : lastPoint ∈ Metric.ball center bound \ {center}) :
    ∃ (firstDirection lastDirection : TangentSpace I center),
      Nonempty (CompatibleLocalHingePiece (I := I) curvature firstPoint lastPoint
        (modelPolarPoint curvature (dist center firstPoint) firstDirection)
        (modelPolarPoint curvature (dist center lastPoint) lastDirection)) := by
  have hfirstNe : firstPoint ≠ center := by
    intro h
    apply hfirst.2
    simpa only [mem_singleton_iff] using h
  have hlastNe : lastPoint ≠ center := by
    intro h
    apply hlast.2
    simpa only [mem_singleton_iff] using h
  have hfirstDistance : dist center firstPoint < bound := by
    simpa only [Metric.mem_ball, dist_comm] using hfirst.1
  have hlastDistance : dist center lastPoint < bound := by
    simpa only [Metric.mem_ball, dist_comm] using hlast.1
  obtain ⟨firstDirection, hfirstUnit, hfirstEndpoint⟩ :=
    exists_unit_expMap_vector (I := I) center firstPoint hfirstNe.symm
  obtain ⟨lastDirection, hlastUnit, hlastEndpoint⟩ :=
    exists_unit_expMap_vector (I := I) center lastPoint hlastNe.symm
  refine ⟨firstDirection, lastDirection, ⟨{
    vertex := center
    firstDirection := firstDirection
    lastDirection := lastDirection
    firstRadius := dist center firstPoint
    lastRadius := dist center lastPoint
    first_unit := hfirstUnit
    last_unit := hlastUnit
    first_positive := dist_pos.mpr hfirstNe.symm
    last_positive := dist_pos.mpr hlastNe.symm
    first_bound := hfirstDistance.trans hboundModel
    last_bound := hlastDistance.trans hboundModel
    first_endpoint := hfirstEndpoint
    last_endpoint := hlastEndpoint
    model_compatible := modelHingeDistance_eq_modelSphereDistance curvature
      (dist center firstPoint) (dist center lastPoint)
        firstDirection lastDirection }⟩⟩

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] [Nonempty N] in
theorem exists_finite_locallyCompatibleHinge_subdivision
    [PerfectSpace N]
    {p q : N} {curve : ℝ → N} (hcurve : IsMetricSegment p q curve)
    (hpq : p ≠ q) (curvature : ℝ) (hcurvature : 0 < curvature) :
    ∃ count : ℕ, 0 < count ∧ ∀ index : Fin count,
      ∃ (center : N) (firstDirection lastDirection : TangentSpace I center),
        Nonempty (CompatibleLocalHingePiece (I := I) curvature
          (curve ((index : ℝ) / count))
          (curve (((index : ℕ) + 1 : ℝ) / count))
          (modelPolarPoint curvature
            (dist center (curve ((index : ℝ) / count))) firstDirection)
          (modelPolarPoint curvature
            (dist center (curve (((index : ℕ) + 1 : ℝ) / count)))
              lastDirection)) := by
  let bound := Real.pi / 4 / Real.sqrt curvature
  have hbound : 0 < bound := by
    dsimp only [bound]
    positivity
  have hboundModel : bound < Real.pi / 2 / Real.sqrt curvature := by
    dsimp only [bound]
    have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
    apply (div_lt_div_iff_of_pos_right hsqrt).2
    linarith [Real.pi_pos]
  obtain ⟨count, hcount, hpieces⟩ :=
    exists_finite_bounded_nondegenerate_subdivision
      (X := N) hcurve hpq bound hbound
  refine ⟨count, hcount, ?_⟩
  intro index
  obtain ⟨center, hcenter⟩ := hpieces index
  have hcountReal : (0 : ℝ) < count := by exact_mod_cast hcount
  have hfirstLast : (index : ℝ) / count <
      ((index : ℕ) + 1 : ℝ) / count := by
    apply (div_lt_div_iff_of_pos_right hcountReal).2
    exact_mod_cast Nat.lt_add_one (index : ℕ)
  have hfirst := hcenter ((index : ℝ) / count) ⟨le_rfl, hfirstLast.le⟩
  have hlast := hcenter (((index : ℕ) + 1 : ℝ) / count)
    ⟨hfirstLast.le, le_rfl⟩
  obtain ⟨firstDirection, lastDirection, piece⟩ :=
    exists_compatibleLocalHingePiece_of_mem_punctured_ball
      (I := I) hboundModel hfirst hlast
  exact ⟨center, firstDirection, lastDirection, piece⟩

set_option maxHeartbeats 1000000 in
theorem exists_uniform_square_grid_control
    {N : Type*} [PseudoMetricSpace N] (fan : ℝ × ℝ → N)
    (hfan : Continuous fan) {bound : ℝ} (hbound : 0 < bound) :
    ∃ count : ℕ, 0 < count ∧ ∀ row column : ℕ,
      row < count → column < count →
      dist (fan ((row : ℝ) / count, (column : ℝ) / count))
          (fan (((row + 1 : ℕ) : ℝ) / count, (column : ℝ) / count)) < bound ∧
      dist (fan ((row : ℝ) / count, (column : ℝ) / count))
          (fan ((row : ℝ) / count, ((column + 1 : ℕ) : ℝ) / count)) < bound ∧
      dist (fan ((row : ℝ) / count, (column : ℝ) / count))
          (fan (((row + 1 : ℕ) : ℝ) / count,
            ((column + 1 : ℕ) : ℝ) / count)) < bound := by
  let square : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have hcompact : IsCompact square := isCompact_Icc.prod isCompact_Icc
  have huniform : UniformContinuousOn fan square :=
    hcompact.uniformContinuousOn_of_continuous hfan.continuousOn
  obtain ⟨delta, hdelta, hcontrol⟩ :=
    (Metric.uniformContinuousOn_iff.mp huniform) bound hbound
  obtain ⟨mesh, hmesh⟩ := exists_nat_one_div_lt hdelta
  let count := mesh + 1
  have hcount : 0 < count := by
    dsimp only [count]
    omega
  have hcountReal : (0 : ℝ) < count := by exact_mod_cast hcount
  have hmeshCount : 1 / (count : ℝ) < delta := by
    simpa only [count, Nat.cast_add, Nat.cast_one] using hmesh
  refine ⟨count, hcount, ?_⟩
  intro row column hrow hcolumn
  have hrowLe : row ≤ count := hrow.le
  have hcolumnLe : column ≤ count := hcolumn.le
  have hrowSuccLe : row + 1 ≤ count := hrow
  have hcolumnSuccLe : column + 1 ≤ count := hcolumn
  have hbaseMem : ((row : ℝ) / count, (column : ℝ) / count) ∈ square := by
    exact ⟨⟨by positivity, (div_le_one hcountReal).2 (by exact_mod_cast hrowLe)⟩,
      ⟨by positivity, (div_le_one hcountReal).2 (by exact_mod_cast hcolumnLe)⟩⟩
  have hrightMem : (((row + 1 : ℕ) : ℝ) / count,
      (column : ℝ) / count) ∈ square := by
    exact ⟨⟨by positivity, (div_le_one hcountReal).2
      (by exact_mod_cast hrowSuccLe)⟩,
      ⟨by positivity, (div_le_one hcountReal).2 (by exact_mod_cast hcolumnLe)⟩⟩
  have hupMem : ((row : ℝ) / count,
      ((column + 1 : ℕ) : ℝ) / count) ∈ square := by
    exact ⟨⟨by positivity, (div_le_one hcountReal).2 (by exact_mod_cast hrowLe)⟩,
      ⟨by positivity, (div_le_one hcountReal).2
        (by exact_mod_cast hcolumnSuccLe)⟩⟩
  have hdiagonalMem : (((row + 1 : ℕ) : ℝ) / count,
      ((column + 1 : ℕ) : ℝ) / count) ∈ square := by
    exact ⟨⟨by positivity, (div_le_one hcountReal).2
      (by exact_mod_cast hrowSuccLe)⟩,
      ⟨by positivity, (div_le_one hcountReal).2
        (by exact_mod_cast hcolumnSuccLe)⟩⟩
  have hrightDistance : dist
      ((row : ℝ) / count, (column : ℝ) / count)
      (((row + 1 : ℕ) : ℝ) / count, (column : ℝ) / count) < delta := by
    rw [Prod.dist_eq, max_lt_iff]
    simp only [dist_self]
    constructor
    · rw [Real.dist_eq]
      have : (((row + 1 : ℕ) : ℝ) / count - (row : ℝ) / count) =
          1 / count := by
        push_cast
        ring
      rw [abs_sub_comm, this, abs_of_pos (by positivity)]
      exact hmeshCount
    · exact hdelta
  have hupDistance : dist
      ((row : ℝ) / count, (column : ℝ) / count)
      ((row : ℝ) / count, ((column + 1 : ℕ) : ℝ) / count) < delta := by
    rw [Prod.dist_eq, max_lt_iff]
    simp only [dist_self]
    constructor
    · exact hdelta
    · rw [Real.dist_eq]
      have : (((column + 1 : ℕ) : ℝ) / count - (column : ℝ) / count) =
          1 / count := by
        push_cast
        ring
      rw [abs_sub_comm, this, abs_of_pos (by positivity)]
      exact hmeshCount
  have hdiagonalDistance : dist
      ((row : ℝ) / count, (column : ℝ) / count)
      (((row + 1 : ℕ) : ℝ) / count,
        ((column + 1 : ℕ) : ℝ) / count) < delta := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq]
      have : (((row + 1 : ℕ) : ℝ) / count - (row : ℝ) / count) =
          1 / count := by
        push_cast
        ring
      rw [abs_sub_comm, this, abs_of_pos (by positivity)]
      exact hmeshCount
    · rw [Real.dist_eq]
      have : (((column + 1 : ℕ) : ℝ) / count - (column : ℝ) / count) =
          1 / count := by
        push_cast
        ring
      rw [abs_sub_comm, this, abs_of_pos (by positivity)]
      exact hmeshCount
  exact ⟨hcontrol _ hbaseMem _ hrightMem hrightDistance,
    hcontrol _ hbaseMem _ hupMem hupDistance,
    hcontrol _ hbaseMem _ hdiagonalMem hdiagonalDistance⟩
structure UniformPuncturedSquareMesh
    {N : Type*} [MetricSpace N] (fan : ℝ × ℝ → N) (bound : ℝ) where
  count : ℕ
  count_pos : 0 < count
  center : ℕ → ℕ → N
  lowerLeft : ∀ row column, row < count → column < count →
    fan ((row : ℝ) / count, (column : ℝ) / count) ∈
      Metric.ball (center row column) bound \ {center row column}
  lowerRight : ∀ row column, row < count → column < count →
    fan (((row + 1 : ℕ) : ℝ) / count, (column : ℝ) / count) ∈
      Metric.ball (center row column) bound \ {center row column}
  upperLeft : ∀ row column, row < count → column < count →
    fan ((row : ℝ) / count, ((column + 1 : ℕ) : ℝ) / count) ∈
      Metric.ball (center row column) bound \ {center row column}
  upperRight : ∀ row column, row < count → column < count →
    fan (((row + 1 : ℕ) : ℝ) / count,
      ((column + 1 : ℕ) : ℝ) / count) ∈
      Metric.ball (center row column) bound \ {center row column}

set_option maxHeartbeats 2000000 in
theorem exists_uniformPuncturedSquareMesh
    {N : Type*} [MetricSpace N] [CompactSpace N] [PerfectSpace N]
    (fan : ℝ × ℝ → N) (hfan : Continuous fan)
    (bound : ℝ) (hbound : 0 < bound) :
    Nonempty (UniformPuncturedSquareMesh fan bound) := by
  obtain ⟨delta, hdelta, hcover⟩ :=
    exists_uniform_bounded_punctured_ball_cover (X := N) bound hbound
  obtain ⟨count, hcount, hgrid⟩ :=
    exists_uniform_square_grid_control fan hfan hdelta
  let base : ℕ → ℕ → N := fun row column =>
    fan ((row : ℝ) / count, (column : ℝ) / count)
  let center : ℕ → ℕ → N := fun row column =>
    Classical.choose (hcover (base row column))
  have hcenter : ∀ row column,
      Metric.ball (base row column) delta ⊆
        Metric.ball (center row column) bound \ {center row column} := by
    intro row column
    exact Classical.choose_spec (hcover (base row column))
  refine ⟨{
    count := count
    count_pos := hcount
    center := center
    lowerLeft := ?_
    lowerRight := ?_
    upperLeft := ?_
    upperRight := ?_ }⟩
  · intro row column _ _
    apply hcenter row column
    rw [Metric.mem_ball, dist_self]
    exact hdelta
  · intro row column hrow hcolumn
    apply hcenter row column
    rw [Metric.mem_ball]
    simpa only [base, dist_comm] using (hgrid row column hrow hcolumn).1
  · intro row column hrow hcolumn
    apply hcenter row column
    rw [Metric.mem_ball]
    simpa only [base, dist_comm] using (hgrid row column hrow hcolumn).2.1
  · intro row column hrow hcolumn
    apply hcenter row column
    rw [Metric.mem_ball]
    simpa only [base, dist_comm] using (hgrid row column hrow hcolumn).2.2
noncomputable def exponentialHingeFan
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    (vertex : N) (first last : TangentSpace I vertex) (point : ℝ × ℝ) : N :=
  expMap (I := I) (M := N) vertex
    (point.1 • ((1 - point.2) • first + point.2 • last))

theorem exponentialHingeFan_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    (vertex : N) (first last : TangentSpace I vertex) :
    Continuous (exponentialHingeFan (I := I) vertex first last) := by
  have hinside : Continuous (fun point : ℝ × ℝ =>
      (1 - point.2) • first + point.2 • last) :=
    (continuous_const.sub continuous_snd).smul continuous_const |>.add
      (continuous_snd.smul continuous_const)
  have htangent : Continuous (fun point : ℝ × ℝ =>
      point.1 • ((1 - point.2) • first + point.2 • last)) :=
    continuous_fst.smul hinside
  exact (expMapFiber_contMDiff_two (I := I) (M := N) vertex).continuous.comp htangent

@[simp] theorem exponentialHingeFan_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    (vertex : N) (first last : TangentSpace I vertex) (angular : ℝ) :
    exponentialHingeFan (I := I) vertex first last (0, angular) = vertex := by
  rw [exponentialHingeFan, zero_smul, expMap_zero]

@[simp] theorem exponentialHingeFan_first
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    (vertex : N) (first last : TangentSpace I vertex) (radial : ℝ) :
    exponentialHingeFan (I := I) vertex first last (radial, 0) =
      expMap (I := I) (M := N) vertex (radial • first) := by
  simp [exponentialHingeFan]

@[simp] theorem exponentialHingeFan_last
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    (vertex : N) (first last : TangentSpace I vertex) (radial : ℝ) :
    exponentialHingeFan (I := I) vertex first last (radial, 1) =
      expMap (I := I) (M := N) vertex (radial • last) := by
  simp [exponentialHingeFan]

structure LocalModelVertex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (curvature : ℝ) (center point : N) where
  direction : TangentSpace I center
  direction_unit : ‖direction‖ = 1
  radius_positive : 0 < dist center point
  radius_bound : dist center point < Real.pi / 2 / Real.sqrt curvature
  endpoint : expMap (I := I) (M := N) center
    ((dist center point) • direction) = point

noncomputable def LocalModelVertex.modelPoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    {curvature : ℝ} {center point : N}
    (vertex : LocalModelVertex (I := I) curvature center point) :
    ModelPolarAmbient (TangentSpace I center) :=
  modelPolarPoint curvature (dist center point) vertex.direction

set_option maxHeartbeats 2000000 in
theorem exists_localModelVertex_of_mem_punctured_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    {curvature bound : ℝ}
    (hboundModel : bound < Real.pi / 2 / Real.sqrt curvature)
    {center point : N} (hpoint : point ∈ Metric.ball center bound \ {center}) :
    Nonempty (LocalModelVertex (I := I) curvature center point) := by
  have hpointNe : point ≠ center := by
    intro h
    apply hpoint.2
    simpa only [mem_singleton_iff] using h
  have hdistance : dist center point < bound := by
    simpa only [Metric.mem_ball, dist_comm] using hpoint.1
  obtain ⟨direction, hdirectionUnit, hdirectionEndpoint⟩ :=
    exists_unit_expMap_vector (I := I) center point hpointNe.symm
  exact ⟨{
    direction := direction
    direction_unit := hdirectionUnit
    radius_positive := dist_pos.mpr hpointNe.symm
    radius_bound := hdistance.trans hboundModel
    endpoint := hdirectionEndpoint }⟩

noncomputable def LocalModelVertex.compatiblePiece
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    {curvature : ℝ} {center firstPoint lastPoint : N}
    (first : LocalModelVertex (I := I) curvature center firstPoint)
    (last : LocalModelVertex (I := I) curvature center lastPoint) :
    CompatibleLocalHingePiece (I := I) curvature firstPoint lastPoint
      first.modelPoint last.modelPoint := {
  vertex := center
  firstDirection := first.direction
  lastDirection := last.direction
  firstRadius := dist center firstPoint
  lastRadius := dist center lastPoint
  first_unit := first.direction_unit
  last_unit := last.direction_unit
  first_positive := first.radius_positive
  last_positive := last.radius_positive
  first_bound := first.radius_bound
  last_bound := last.radius_bound
  first_endpoint := first.endpoint
  last_endpoint := last.endpoint
  model_compatible := modelHingeDistance_eq_modelSphereDistance curvature
    (dist center firstPoint) (dist center lastPoint) first.direction last.direction }

structure CoherentLocalHingeCell
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (curvature : ℝ) (center lowerLeft lowerRight upperLeft upperRight : N) where
  lowerLeftModel : LocalModelVertex (I := I) curvature center lowerLeft
  lowerRightModel : LocalModelVertex (I := I) curvature center lowerRight
  upperLeftModel : LocalModelVertex (I := I) curvature center upperLeft
  upperRightModel : LocalModelVertex (I := I) curvature center upperRight

set_option maxHeartbeats 3000000 in
theorem exists_coherentLocalHingeCell
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    {curvature bound : ℝ}
    (hboundModel : bound < Real.pi / 2 / Real.sqrt curvature)
    {center lowerLeft lowerRight upperLeft upperRight : N}
    (hlowerLeft : lowerLeft ∈ Metric.ball center bound \ {center})
    (hlowerRight : lowerRight ∈ Metric.ball center bound \ {center})
    (hupperLeft : upperLeft ∈ Metric.ball center bound \ {center})
    (hupperRight : upperRight ∈ Metric.ball center bound \ {center}) :
    Nonempty (CoherentLocalHingeCell (I := I) curvature center
      lowerLeft lowerRight upperLeft upperRight) := by
  let lowerLeftModel := Classical.choice
    (exists_localModelVertex_of_mem_punctured_ball
      (I := I) hboundModel hlowerLeft)
  let lowerRightModel := Classical.choice
    (exists_localModelVertex_of_mem_punctured_ball
      (I := I) hboundModel hlowerRight)
  let upperLeftModel := Classical.choice
    (exists_localModelVertex_of_mem_punctured_ball
      (I := I) hboundModel hupperLeft)
  let upperRightModel := Classical.choice
    (exists_localModelVertex_of_mem_punctured_ball
      (I := I) hboundModel hupperRight)
  exact ⟨{
    lowerLeftModel := lowerLeftModel
    lowerRightModel := lowerRightModel
    upperLeftModel := upperLeftModel
    upperRightModel := upperRightModel }⟩

noncomputable def CoherentLocalHingeCell.lowerPiece
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    {curvature : ℝ} {center lowerLeft lowerRight upperLeft upperRight : N}
    (cell : CoherentLocalHingeCell (I := I) curvature center
      lowerLeft lowerRight upperLeft upperRight) :=
  cell.lowerLeftModel.compatiblePiece cell.lowerRightModel

noncomputable def CoherentLocalHingeCell.rightPiece
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    {curvature : ℝ} {center lowerLeft lowerRight upperLeft upperRight : N}
    (cell : CoherentLocalHingeCell (I := I) curvature center
      lowerLeft lowerRight upperLeft upperRight) :=
  cell.lowerRightModel.compatiblePiece cell.upperRightModel

noncomputable def CoherentLocalHingeCell.upperPiece
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    {curvature : ℝ} {center lowerLeft lowerRight upperLeft upperRight : N}
    (cell : CoherentLocalHingeCell (I := I) curvature center
      lowerLeft lowerRight upperLeft upperRight) :=
  cell.upperLeftModel.compatiblePiece cell.upperRightModel

noncomputable def CoherentLocalHingeCell.leftPiece
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    {curvature : ℝ} {center lowerLeft lowerRight upperLeft upperRight : N}
    (cell : CoherentLocalHingeCell (I := I) curvature center
      lowerLeft lowerRight upperLeft upperRight) :=
  cell.lowerLeftModel.compatiblePiece cell.upperLeftModel

noncomputable def CoherentLocalHingeCell.diagonalPiece
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    {curvature : ℝ} {center lowerLeft lowerRight upperLeft upperRight : N}
    (cell : CoherentLocalHingeCell (I := I) curvature center
      lowerLeft lowerRight upperLeft upperRight) :=
  cell.lowerLeftModel.compatiblePiece cell.upperRightModel

structure CoherentLocalHingeFanMesh
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (curvature bound : ℝ) (fan : ℝ × ℝ → N) where
  mesh : UniformPuncturedSquareMesh fan bound
  cells : ∀ row column, row < mesh.count → column < mesh.count →
    CoherentLocalHingeCell (I := I) curvature (mesh.center row column)
      (fan ((row : ℝ) / mesh.count, (column : ℝ) / mesh.count))
      (fan (((row + 1 : ℕ) : ℝ) / mesh.count,
        (column : ℝ) / mesh.count))
      (fan ((row : ℝ) / mesh.count,
        ((column + 1 : ℕ) : ℝ) / mesh.count))
      (fan (((row + 1 : ℕ) : ℝ) / mesh.count,
        ((column + 1 : ℕ) : ℝ) / mesh.count))

set_option maxHeartbeats 4000000 in
theorem exists_coherentLocalHingeFanMesh
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [PerfectSpace N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    {curvature bound : ℝ}
    (hboundModel : bound < Real.pi / 2 / Real.sqrt curvature)
    (fan : ℝ × ℝ → N) (hfan : Continuous fan) (hbound : 0 < bound) :
    Nonempty (CoherentLocalHingeFanMesh (I := I) curvature bound fan) := by
  let mesh := Classical.choice
    (exists_uniformPuncturedSquareMesh fan hfan bound hbound)
  let cells := fun row column (hrow : row < mesh.count)
      (hcolumn : column < mesh.count) => Classical.choice
    (exists_coherentLocalHingeCell (I := I) hboundModel
      (mesh.lowerLeft row column hrow hcolumn)
      (mesh.lowerRight row column hrow hcolumn)
      (mesh.upperLeft row column hrow hcolumn)
      (mesh.upperRight row column hrow hcolumn))
  exact ⟨{ mesh := mesh, cells := cells }⟩

set_option maxHeartbeats 4000000 in
theorem exists_coherent_exponentialHingeFanMesh
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [ConnectedSpace N] [Nonempty N]
    [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (hdim : 2 ≤ Module.finrank ℝ E) {curvature : ℝ}
    (hcurvature : 0 < curvature)
    (vertex : N) (first last : TangentSpace I vertex) :
    Nonempty (CoherentLocalHingeFanMesh (I := I) curvature
      (Real.pi / 4 / Real.sqrt curvature)
      (exponentialHingeFan (I := I) vertex first last)) := by
  letI : PerfectSpace N :=
    perfectSpace_of_connected_positive_manifold_finrank (I := I) (by omega)
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hbound : 0 < Real.pi / 4 / Real.sqrt curvature := by positivity
  have hboundModel : Real.pi / 4 / Real.sqrt curvature <
      Real.pi / 2 / Real.sqrt curvature := by
    apply (div_lt_div_iff_of_pos_right hsqrt).2
    linarith [Real.pi_pos]
  exact exists_coherentLocalHingeFanMesh (I := I) hboundModel
    (exponentialHingeFan (I := I) vertex first last)
    (exponentialHingeFan_continuous (I := I) vertex first last) hbound

noncomputable def reverseMetricSegment
    {X : Type*} (curve : ℝ → X) (time : ℝ) : X :=
  curve (1 - time)

theorem IsMetricSegment.reverse
    {X : Type*} [PseudoMetricSpace X]
    {first second : X} {curve : ℝ → X}
    (hcurve : IsMetricSegment first second curve) :
    IsMetricSegment second first (reverseMetricSegment curve) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [reverseMetricSegment, sub_zero, hcurve.end_eq]
  · norm_num [reverseMetricSegment, hcurve.start_eq]
  · intro s hs t ht
    rw [reverseMetricSegment, reverseMetricSegment,
      hcurve.dist_eq (1 - s) (by constructor <;> linarith [hs.1, hs.2])
        (1 - t) (by constructor <;> linarith [ht.1, ht.2])]
    rw [dist_comm first second]
    congr 1
    rw [abs_sub_comm]
    congr 1
    ring

structure SelectedMinimizingEdge (first second : N) where
  curve : ℝ → N
  isMetricSegment : IsMetricSegment first second curve

structure CoherentMinimizingGeodesicEdge (first second : N) where
  forward : TangentSpace I first
  backward : TangentSpace I second
  forward_norm : ‖forward‖ = dist first second
  backward_norm : ‖backward‖ = dist second first
  forward_endpoint : expMap (I := I) (M := N) first forward = second
  backward_endpoint : expMap (I := I) (M := N) second backward = first
  reverse_geodesic : ∀ time,
    geodesic (I := I) (M := N) second backward time =
      geodesic (I := I) (M := N) first forward (1 - time)
  forward_minimizing : IsMetricSegment first second
    (geodesic (I := I) (M := N) first forward)

noncomputable def CoherentMinimizingGeodesicEdge.toSelectedMinimizingEdge
    {first second : N} (edge : CoherentMinimizingGeodesicEdge (I := I) first second) :
    SelectedMinimizingEdge first second where
  curve := geodesic (I := I) (M := N) first edge.forward
  isMetricSegment := edge.forward_minimizing

noncomputable def CoherentMinimizingGeodesicEdge.reverse
    {first second : N} (edge : CoherentMinimizingGeodesicEdge (I := I) first second) :
    CoherentMinimizingGeodesicEdge (I := I) second first where
  forward := edge.backward
  backward := edge.forward
  forward_norm := edge.backward_norm
  backward_norm := edge.forward_norm
  forward_endpoint := edge.backward_endpoint
  backward_endpoint := edge.forward_endpoint
  reverse_geodesic := by
    intro time
    have hreverse := edge.reverse_geodesic (1 - time)
    simpa only [sub_sub_cancel] using hreverse.symm
  forward_minimizing := by
    have hreverse := edge.forward_minimizing.reverse
    convert hreverse using 1
    funext time
    exact edge.reverse_geodesic time

noncomputable def CoherentMinimizingGeodesicEdge.unitForward
    {first second : N}
    (edge : CoherentMinimizingGeodesicEdge (I := I) first second) :
    TangentSpace I first :=
  (dist first second)⁻¹ • edge.forward

omit [CompleteSpace E] [Nonempty N]
  [IsRiemannianManifold I N] in
theorem CoherentMinimizingGeodesicEdge.unitForward_norm
    {first second : N}
    (edge : CoherentMinimizingGeodesicEdge (I := I) first second)
    (hfirstSecond : first ≠ second) : ‖edge.unitForward‖ = 1 := by
  have hdistance : 0 < dist first second := dist_pos.mpr hfirstSecond
  unfold unitForward
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdistance),
    edge.forward_norm]
  exact inv_mul_cancel₀ hdistance.ne'

omit [CompleteSpace E] [Nonempty N]
  [IsRiemannianManifold I N] in
theorem CoherentMinimizingGeodesicEdge.distance_smul_unitForward
    {first second : N}
    (edge : CoherentMinimizingGeodesicEdge (I := I) first second)
    (hfirstSecond : first ≠ second) :
    (dist first second) • edge.unitForward = edge.forward := by
  have hdistance : 0 < dist first second := dist_pos.mpr hfirstSecond
  unfold unitForward
  rw [smul_smul, mul_inv_cancel₀ hdistance.ne', one_smul]

omit [CompleteSpace E] [Nonempty N] [IsRiemannianManifold I N] in
theorem CoherentMinimizingGeodesicEdge.unitForward_endpoint
    {first second : N}
    (edge : CoherentMinimizingGeodesicEdge (I := I) first second)
    (hfirstSecond : first ≠ second) :
    expMap (I := I) (M := N) first
      ((dist first second) • edge.unitForward) = second := by
  rw [edge.distance_smul_unitForward hfirstSecond, edge.forward_endpoint]

structure StraightMinimizingGeodesicEdgePair
    (first middle last : N) where
  firstMiddle : CoherentMinimizingGeodesicEdge (I := I) first middle
  middleLast : CoherentMinimizingGeodesicEdge (I := I) middle last
  first_ne_middle : first ≠ middle
  middle_ne_last : middle ≠ last
  distance_add : dist first last = dist first middle + dist middle last
  angle_eq_pi : InnerProductGeometry.angle
    firstMiddle.reverse.unitForward middleLast.unitForward = Real.pi

omit [CompleteSpace E] [Nonempty N] [IsRiemannianManifold I N] in
theorem geodesic_zero_eq (point : N) (time : ℝ) :
    geodesic (I := I) (M := N) point 0 time = point := by
  let initial : TangentBundle I N := ⟨point, 0⟩
  have hscale := congrArg Bundle.TotalSpace.proj
    (globalGeodesicOrbit_scale (I := I) (M := N) initial 0 time)
  simpa only [geodesic, initial, Submission.GeodesicFlow.fiberScale,
    zero_smul, mul_zero, globalGeodesicOrbit_initial] using hscale

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] [Nonempty N] in
include I in
theorem exists_coherentMinimizingGeodesicEdge (first second : N) :
    Nonempty (CoherentMinimizingGeodesicEdge (I := I) first second) := by
  by_cases hfirstSecond : first = second
  · subst second
    refine ⟨{
      forward := 0
      backward := 0
      forward_norm := by simp
      backward_norm := by simp
      forward_endpoint := by simp only [expMap_zero]
      backward_endpoint := by simp only [expMap_zero]
      reverse_geodesic := by
        intro time
        rw [geodesic_zero_eq, geodesic_zero_eq]
      forward_minimizing := ?_ }⟩
    refine ⟨?_, ?_, ?_⟩
    · exact geodesic_zero_eq (I := I) first 0
    · exact geodesic_zero_eq (I := I) first 1
    · intro source _ target _
      rw [geodesic_zero_eq, geodesic_zero_eq, dist_self]
      simp
  · obtain ⟨initial, hbase, hnorm, hendpoint, hminimizing⟩ :=
      exists_globalGeodesicOrbit_metricSegment (I := I) first second hfirstSecond
    rcases initial with ⟨base, forward⟩
    change base = first at hbase
    subst base
    let initial : TangentBundle I N := ⟨first, forward⟩
    let terminal : TangentBundle I N :=
      globalGeodesicOrbit (I := I) (M := N) initial 1
    have hterminalBase : terminal.1 = second := by
      simpa only [terminal, initial] using hendpoint
    let backward : TangentSpace I second := hterminalBase ▸ (-terminal.2)
    have hreverseInitial : (⟨second, backward⟩ : TangentBundle I N) =
        Submission.GeodesicFlow.fiberScale I (-1) terminal := by
      apply Bundle.TotalSpace.ext
      · exact hterminalBase.symm
      · simpa only [backward, Submission.GeodesicFlow.fiberScale,
          neg_one_smul] using eqRec_heq hterminalBase (-terminal.2)
    have hterminalNorm : ‖terminal.2‖ = ‖forward‖ := by
      have hnormConservation := tangentNorm_conservation (I := I) (M := N)
        (globalGeodesicOrbit (I := I) (M := N) initial)
        ((globalGeodesicOrbit_isMIntegralCurve (I := I) (M := N) initial).isMIntegralCurveOn
          (Ioo (-1) 2))
        1 (by constructor <;> norm_num) 0 (by constructor <;> norm_num)
      rw [globalGeodesicOrbit_initial] at hnormConservation
      simpa only [terminal, initial] using hnormConservation
    have hbackwardNorm : ‖backward‖ = dist second first := by
      dsimp only [backward]
      cases hterminalBase
      rw [norm_neg, hterminalNorm, hnorm, dist_comm]
    have hreverseGeodesic (time : ℝ) :
        geodesic (I := I) (M := N) second backward time =
          geodesic (I := I) (M := N) first forward (1 - time) := by
      change (globalGeodesicOrbit (I := I) (M := N)
          (⟨second, backward⟩ : TangentBundle I N) time).1 =
        (globalGeodesicOrbit (I := I) (M := N) initial (1 - time)).1
      rw [hreverseInitial]
      calc
        (globalGeodesicOrbit (I := I) (M := N)
            (Submission.GeodesicFlow.fiberScale I (-1) terminal) time).1 =
            (Submission.GeodesicFlow.fiberScale I (-1)
              (globalGeodesicOrbit (I := I) (M := N) terminal
                (time * (-1)))).1 := by
              simpa only [Submission.GeodesicFlow.fiberScale] using
                congrArg Bundle.TotalSpace.proj
                  (globalGeodesicOrbit_scale (I := I) (M := N) terminal (-1) time)
        _ = (Submission.GeodesicFlow.fiberScale I (-1)
              (globalGeodesicOrbit (I := I) (M := N) terminal (-time))).1 := by
              congr 3
              ring
        _ = (globalGeodesicOrbit (I := I) (M := N) terminal (-time)).1 := rfl
        _ = (globalGeodesicOrbit (I := I) (M := N) initial (-time + 1)).1 := by
              exact congrArg Bundle.TotalSpace.proj
                (globalGeodesicOrbit_add (I := I) (M := N) initial 1 (-time))
        _ = (globalGeodesicOrbit (I := I) (M := N) initial (1 - time)).1 := by
              congr 2
              ring
    have hforwardEndpoint : expMap (I := I) (M := N) first forward = second := by
      simpa only [expMap, geodesic, initial] using hendpoint
    have hbackwardEndpoint : expMap (I := I) (M := N) second backward = first := by
      rw [expMap, hreverseGeodesic 1]
      norm_num only [sub_self]
      change (globalGeodesicOrbit (I := I) (M := N)
        (⟨first, forward⟩ : TangentBundle I N) 0).1 = first
      rw [globalGeodesicOrbit_initial]
    exact ⟨{
      forward := forward
      backward := backward
      forward_norm := hnorm
      backward_norm := hbackwardNorm
      forward_endpoint := hforwardEndpoint
      backward_endpoint := hbackwardEndpoint
      reverse_geodesic := hreverseGeodesic
      forward_minimizing := by
        change IsMetricSegment first second
          (fun time => (globalGeodesicOrbit (I := I) (M := N)
            (⟨first, forward⟩ : TangentBundle I N) time).1)
        exact hminimizing }⟩

noncomputable def SelectedMinimizingEdge.reverse
    {first second : N} (edge : SelectedMinimizingEdge first second) :
    SelectedMinimizingEdge second first where
  curve := reverseMetricSegment edge.curve
  isMetricSegment := edge.isMetricSegment.reverse

omit [CompleteSpace E] [T2Space N] [Nonempty N] in
include I in
theorem exists_selectedMinimizingEdge (first second : N) :
    Nonempty (SelectedMinimizingEdge first second) := by
  obtain ⟨curve, hcurve⟩ := exists_global_metric_segment (I := I) first second
  exact ⟨⟨curve, hcurve⟩⟩

noncomputable def squareGridVertex
    {X : Type*} (fan : ℝ × ℝ → X) (count row column : ℕ) : X :=
  fan ((row : ℝ) / count, (column : ℝ) / count)

structure OrientedMinimizingMetricTriangle
    (first second third : N) where
  firstSecond : SelectedMinimizingEdge first second
  secondThird : SelectedMinimizingEdge second third
  thirdFirst : SelectedMinimizingEdge third first

structure SharedMinimizingEdgeFanMesh
    (bound : ℝ) (fan : ℝ × ℝ → N) where
  mesh : UniformPuncturedSquareMesh fan bound
  rowStepEdge : ∀ row column, row < mesh.count → column ≤ mesh.count →
    SelectedMinimizingEdge
      (squareGridVertex fan mesh.count row column)
      (squareGridVertex fan mesh.count (row + 1) column)
  columnStepEdge : ∀ row column, row ≤ mesh.count → column < mesh.count →
    SelectedMinimizingEdge
      (squareGridVertex fan mesh.count row column)
      (squareGridVertex fan mesh.count row (column + 1))
  diagonalEdge : ∀ row column, row < mesh.count → column < mesh.count →
    SelectedMinimizingEdge
      (squareGridVertex fan mesh.count row column)
      (squareGridVertex fan mesh.count (row + 1) (column + 1))

noncomputable def SharedMinimizingEdgeFanMesh.lowerTriangle
    {bound : ℝ} {fan : ℝ × ℝ → N}
    (shared : SharedMinimizingEdgeFanMesh bound fan)
    (row column : ℕ) (hrow : row < shared.mesh.count)
    (hcolumn : column < shared.mesh.count) :
    OrientedMinimizingMetricTriangle
      (squareGridVertex fan shared.mesh.count row column)
      (squareGridVertex fan shared.mesh.count (row + 1) column)
      (squareGridVertex fan shared.mesh.count (row + 1) (column + 1)) where
  firstSecond := shared.rowStepEdge row column hrow hcolumn.le
  secondThird := shared.columnStepEdge (row + 1) column hrow hcolumn
  thirdFirst := (shared.diagonalEdge row column hrow hcolumn).reverse

noncomputable def SharedMinimizingEdgeFanMesh.upperTriangle
    {bound : ℝ} {fan : ℝ × ℝ → N}
    (shared : SharedMinimizingEdgeFanMesh bound fan)
    (row column : ℕ) (hrow : row < shared.mesh.count)
    (hcolumn : column < shared.mesh.count) :
    OrientedMinimizingMetricTriangle
      (squareGridVertex fan shared.mesh.count row column)
      (squareGridVertex fan shared.mesh.count (row + 1) (column + 1))
      (squareGridVertex fan shared.mesh.count row (column + 1)) where
  firstSecond := shared.diagonalEdge row column hrow hcolumn
  secondThird := (shared.rowStepEdge row (column + 1) hrow hcolumn).reverse
  thirdFirst := (shared.columnStepEdge row column hrow.le hcolumn).reverse

omit [T2Space N] [CompactSpace N] [Nonempty N] in
@[simp] theorem SharedMinimizingEdgeFanMesh.lowerTriangle_firstSecond
    {bound : ℝ} {fan : ℝ × ℝ → N}
    (shared : SharedMinimizingEdgeFanMesh bound fan)
    (row column : ℕ) (hrow : row < shared.mesh.count)
    (hcolumn : column < shared.mesh.count) :
    (shared.lowerTriangle row column hrow hcolumn).firstSecond =
      shared.rowStepEdge row column hrow hcolumn.le := rfl

omit [T2Space N] [CompactSpace N] [Nonempty N] in
@[simp] theorem SharedMinimizingEdgeFanMesh.lowerTriangle_diagonal
    {bound : ℝ} {fan : ℝ × ℝ → N}
    (shared : SharedMinimizingEdgeFanMesh bound fan)
    (row column : ℕ) (hrow : row < shared.mesh.count)
    (hcolumn : column < shared.mesh.count) :
    (shared.lowerTriangle row column hrow hcolumn).thirdFirst =
      (shared.diagonalEdge row column hrow hcolumn).reverse := rfl

omit [T2Space N] [CompactSpace N] [Nonempty N] in
@[simp] theorem SharedMinimizingEdgeFanMesh.upperTriangle_diagonal
    {bound : ℝ} {fan : ℝ × ℝ → N}
    (shared : SharedMinimizingEdgeFanMesh bound fan)
    (row column : ℕ) (hrow : row < shared.mesh.count)
    (hcolumn : column < shared.mesh.count) :
    (shared.upperTriangle row column hrow hcolumn).firstSecond =
      shared.diagonalEdge row column hrow hcolumn := rfl

set_option maxHeartbeats 4000000 in
omit [CompleteSpace E] [T2Space N] [Nonempty N] in
include I in
theorem exists_sharedMinimizingEdgeFanMesh
    [PerfectSpace N]
    (fan : ℝ × ℝ → N) (hfan : Continuous fan)
    (bound : ℝ) (hbound : 0 < bound) :
    Nonempty (SharedMinimizingEdgeFanMesh bound fan) := by
  let mesh := Classical.choice
    (exists_uniformPuncturedSquareMesh fan hfan bound hbound)
  let rowStepEdge := fun row column (_ : row < mesh.count)
      (_ : column ≤ mesh.count) => Classical.choice
    (exists_selectedMinimizingEdge (I := I)
      (squareGridVertex fan mesh.count row column)
      (squareGridVertex fan mesh.count (row + 1) column))
  let columnStepEdge := fun row column (_ : row ≤ mesh.count)
      (_ : column < mesh.count) => Classical.choice
    (exists_selectedMinimizingEdge (I := I)
      (squareGridVertex fan mesh.count row column)
      (squareGridVertex fan mesh.count row (column + 1)))
  let diagonalEdge := fun row column (_ : row < mesh.count)
      (_ : column < mesh.count) => Classical.choice
    (exists_selectedMinimizingEdge (I := I)
      (squareGridVertex fan mesh.count row column)
      (squareGridVertex fan mesh.count (row + 1) (column + 1)))
  exact ⟨{
    mesh := mesh
    rowStepEdge := rowStepEdge
    columnStepEdge := columnStepEdge
    diagonalEdge := diagonalEdge }⟩

set_option maxHeartbeats 4000000 in
theorem exists_sharedMinimizingEdge_exponentialHingeFanMesh
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [ConnectedSpace N] [Nonempty N]
    [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (vertex : N) (first last : TangentSpace I vertex)
    (bound : ℝ) (hbound : 0 < bound) :
    Nonempty (SharedMinimizingEdgeFanMesh bound
      (exponentialHingeFan (I := I) vertex first last)) := by
  letI : PerfectSpace N :=
    perfectSpace_of_connected_positive_manifold_finrank (I := I) (by omega)
  exact exists_sharedMinimizingEdgeFanMesh (I := I)
    (exponentialHingeFan (I := I) vertex first last)
    (exponentialHingeFan_continuous (I := I) vertex first last) bound hbound

structure OrientedCoherentMinimizingGeodesicTriangle
    (first second third : N) where
  firstSecond : CoherentMinimizingGeodesicEdge (I := I) first second
  secondThird : CoherentMinimizingGeodesicEdge (I := I) second third
  thirdFirst : CoherentMinimizingGeodesicEdge (I := I) third first

noncomputable def OrientedCoherentMinimizingGeodesicTriangle.toMetricTriangle
    {first second third : N}
    (triangle : OrientedCoherentMinimizingGeodesicTriangle
      (I := I) first second third) :
    OrientedMinimizingMetricTriangle first second third where
  firstSecond := triangle.firstSecond.toSelectedMinimizingEdge
  secondThird := triangle.secondThird.toSelectedMinimizingEdge
  thirdFirst := triangle.thirdFirst.toSelectedMinimizingEdge

structure SharedCoherentMinimizingGeodesicEdgeFanMesh
    (bound : ℝ) (fan : ℝ × ℝ → N) where
  mesh : UniformPuncturedSquareMesh fan bound
  rowStepEdge : ∀ row column, row < mesh.count → column ≤ mesh.count →
    CoherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex fan mesh.count row column)
      (squareGridVertex fan mesh.count (row + 1) column)
  columnStepEdge : ∀ row column, row ≤ mesh.count → column < mesh.count →
    CoherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex fan mesh.count row column)
      (squareGridVertex fan mesh.count row (column + 1))
  diagonalEdge : ∀ row column, row < mesh.count → column < mesh.count →
    CoherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex fan mesh.count row column)
      (squareGridVertex fan mesh.count (row + 1) (column + 1))

noncomputable def SharedCoherentMinimizingGeodesicEdgeFanMesh.toSharedMinimizingEdgeFanMesh
    {bound : ℝ} {fan : ℝ × ℝ → N}
    (shared : SharedCoherentMinimizingGeodesicEdgeFanMesh (I := I) bound fan) :
    SharedMinimizingEdgeFanMesh bound fan where
  mesh := shared.mesh
  rowStepEdge := fun row column hrow hcolumn =>
    (shared.rowStepEdge row column hrow hcolumn).toSelectedMinimizingEdge
  columnStepEdge := fun row column hrow hcolumn =>
    (shared.columnStepEdge row column hrow hcolumn).toSelectedMinimizingEdge
  diagonalEdge := fun row column hrow hcolumn =>
    (shared.diagonalEdge row column hrow hcolumn).toSelectedMinimizingEdge

noncomputable def SharedCoherentMinimizingGeodesicEdgeFanMesh.lowerTriangle
    {bound : ℝ} {fan : ℝ × ℝ → N}
    (shared : SharedCoherentMinimizingGeodesicEdgeFanMesh (I := I) bound fan)
    (row column : ℕ) (hrow : row < shared.mesh.count)
    (hcolumn : column < shared.mesh.count) :
    OrientedCoherentMinimizingGeodesicTriangle (I := I)
      (squareGridVertex fan shared.mesh.count row column)
      (squareGridVertex fan shared.mesh.count (row + 1) column)
      (squareGridVertex fan shared.mesh.count (row + 1) (column + 1)) where
  firstSecond := shared.rowStepEdge row column hrow hcolumn.le
  secondThird := shared.columnStepEdge (row + 1) column hrow hcolumn
  thirdFirst := (shared.diagonalEdge row column hrow hcolumn).reverse

noncomputable def SharedCoherentMinimizingGeodesicEdgeFanMesh.upperTriangle
    {bound : ℝ} {fan : ℝ × ℝ → N}
    (shared : SharedCoherentMinimizingGeodesicEdgeFanMesh (I := I) bound fan)
    (row column : ℕ) (hrow : row < shared.mesh.count)
    (hcolumn : column < shared.mesh.count) :
    OrientedCoherentMinimizingGeodesicTriangle (I := I)
      (squareGridVertex fan shared.mesh.count row column)
      (squareGridVertex fan shared.mesh.count (row + 1) (column + 1))
      (squareGridVertex fan shared.mesh.count row (column + 1)) where
  firstSecond := shared.diagonalEdge row column hrow hcolumn
  secondThird := (shared.rowStepEdge row (column + 1) hrow hcolumn).reverse
  thirdFirst := (shared.columnStepEdge row column hrow.le hcolumn).reverse

set_option maxHeartbeats 4000000 in
omit [CompleteSpace E] [Nonempty N] in
include I in
theorem exists_sharedCoherentMinimizingGeodesicEdgeFanMesh
    [PerfectSpace N]
    (fan : ℝ × ℝ → N) (hfan : Continuous fan)
    (bound : ℝ) (hbound : 0 < bound) :
    Nonempty (SharedCoherentMinimizingGeodesicEdgeFanMesh
      (I := I) bound fan) := by
  let mesh := Classical.choice
    (exists_uniformPuncturedSquareMesh fan hfan bound hbound)
  let rowStepEdge := fun row column (_ : row < mesh.count)
      (_ : column ≤ mesh.count) => Classical.choice
    (exists_coherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex fan mesh.count row column)
      (squareGridVertex fan mesh.count (row + 1) column))
  let columnStepEdge := fun row column (_ : row ≤ mesh.count)
      (_ : column < mesh.count) => Classical.choice
    (exists_coherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex fan mesh.count row column)
      (squareGridVertex fan mesh.count row (column + 1)))
  let diagonalEdge := fun row column (_ : row < mesh.count)
      (_ : column < mesh.count) => Classical.choice
    (exists_coherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex fan mesh.count row column)
      (squareGridVertex fan mesh.count (row + 1) (column + 1)))
  exact ⟨{
    mesh := mesh
    rowStepEdge := rowStepEdge
    columnStepEdge := columnStepEdge
    diagonalEdge := diagonalEdge }⟩

set_option maxHeartbeats 4000000 in
theorem exists_sharedCoherentMinimizingGeodesicEdge_exponentialHingeFanMesh
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [ConnectedSpace N] [Nonempty N]
    [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (vertex : N) (first last : TangentSpace I vertex)
    (bound : ℝ) (hbound : 0 < bound) :
    Nonempty (SharedCoherentMinimizingGeodesicEdgeFanMesh (I := I) bound
      (exponentialHingeFan (I := I) vertex first last)) := by
  letI : PerfectSpace N :=
    perfectSpace_of_connected_positive_manifold_finrank (I := I) (by omega)
  exact exists_sharedCoherentMinimizingGeodesicEdgeFanMesh (I := I)
    (exponentialHingeFan (I := I) vertex first last)
    (exponentialHingeFan_continuous (I := I) vertex first last) bound hbound

noncomputable def rotateOrthonormalDirection
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first orthogonal : V) (angle : ℝ) : V :=
  Real.cos angle • first + Real.sin angle • orthogonal

theorem rotateOrthonormalDirection_norm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {first orthogonal : V}
    (hfirst : ‖first‖ = 1) (horthogonal : ‖orthogonal‖ = 1)
    (hinner : inner ℝ first orthogonal = 0) (angle : ℝ) :
    ‖rotateOrthonormalDirection first orthogonal angle‖ = 1 := by
  have hreverse : inner ℝ orthogonal first = 0 := by
    rw [real_inner_comm, hinner]
  have hfirstInner : inner ℝ first first = 1 := by
    rw [real_inner_self_eq_norm_sq, hfirst]
    norm_num
  have horthogonalInner : inner ℝ orthogonal orthogonal = 1 := by
    rw [real_inner_self_eq_norm_sq, horthogonal]
    norm_num
  have htrig := Real.sin_sq_add_cos_sq angle
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1),
    ← real_inner_self_eq_norm_sq]
  simp only [rotateOrthonormalDirection, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hfirstInner,
    horthogonalInner, hinner, hreverse]
  nlinarith

@[simp] theorem rotateOrthonormalDirection_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first orthogonal : V) :
    rotateOrthonormalDirection first orthogonal 0 = first := by
  simp [rotateOrthonormalDirection]

@[simp] theorem rotateOrthonormalDirection_pi
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first orthogonal : V) :
    rotateOrthonormalDirection first orthogonal Real.pi = -first := by
  simp [rotateOrthonormalDirection]

theorem rotateOrthonormalDirection_continuous
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (first orthogonal : V) :
    Continuous (rotateOrthonormalDirection first orthogonal) := by
  exact (Real.continuous_cos.smul continuous_const).add
    (Real.continuous_sin.smul continuous_const)

theorem modelHingeDistance_rotateOrthonormalDirection_continuous
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature firstRadius lastRadius : ℝ) (first orthogonal : V) :
    Continuous (fun angle => modelHingeDistance curvature
      firstRadius lastRadius first
        (rotateOrthonormalDirection first orthogonal angle)) := by
  unfold modelHingeDistance modelHingeAngle modelPolarPoint
    rotateOrthonormalDirection
  fun_prop

theorem modelHingeDistance_rotateOrthonormalDirection_strictMonoOn
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature firstRadius lastRadius : ℝ}
    {first orthogonal : V}
    (hcurvature : 0 < curvature)
    (hfirstRadius : 0 < firstRadius) (hlastRadius : 0 < lastRadius)
    (hfirstBound : firstRadius < Real.pi / Real.sqrt curvature)
    (hlastBound : lastRadius < Real.pi / Real.sqrt curvature)
    (hfirstUnit : ‖first‖ = 1) (horthogonalUnit : ‖orthogonal‖ = 1)
    (horthogonal : inner ℝ first orthogonal = 0) :
    StrictMonoOn (fun angle => modelHingeDistance curvature
      firstRadius lastRadius first
        (rotateOrthonormalDirection first orthogonal angle))
      (Icc (0 : ℝ) Real.pi) := by
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hfirstAnglePositive : 0 < Real.sqrt curvature * firstRadius :=
    mul_pos hsqrt hfirstRadius
  have hlastAnglePositive : 0 < Real.sqrt curvature * lastRadius :=
    mul_pos hsqrt hlastRadius
  have hfirstAnglePi : Real.sqrt curvature * firstRadius < Real.pi := by
    simpa only [mul_comm] using (lt_div_iff₀ hsqrt).mp hfirstBound
  have hlastAnglePi : Real.sqrt curvature * lastRadius < Real.pi := by
    simpa only [mul_comm] using (lt_div_iff₀ hsqrt).mp hlastBound
  have hfirstSin : 0 < Real.sin (Real.sqrt curvature * firstRadius) :=
    Real.sin_pos_of_pos_of_lt_pi hfirstAnglePositive hfirstAnglePi
  have hlastSin : 0 < Real.sin (Real.sqrt curvature * lastRadius) :=
    Real.sin_pos_of_pos_of_lt_pi hlastAnglePositive hlastAnglePi
  have hfirstInner : inner ℝ first first = 1 := by
    rw [real_inner_self_eq_norm_sq, hfirstUnit]
    norm_num
  intro firstAngle hfirstAngle lastAngle hlastAngle hangle
  have hcos : Real.cos lastAngle < Real.cos firstAngle :=
    Real.strictAntiOn_cos hfirstAngle hlastAngle hangle
  have hinner (angle : ℝ) : inner ℝ
      (modelPolarPoint curvature firstRadius first)
      (modelPolarPoint curvature lastRadius
        (rotateOrthonormalDirection first orthogonal angle)) =
      Real.cos (Real.sqrt curvature * firstRadius) *
          Real.cos (Real.sqrt curvature * lastRadius) +
        Real.sin (Real.sqrt curvature * firstRadius) *
          Real.sin (Real.sqrt curvature * lastRadius) * Real.cos angle := by
    rw [modelPolarPoint_inner]
    congr 1
    simp only [rotateOrthonormalDirection, inner_add_right,
      real_inner_smul_right, hfirstInner, horthogonal, mul_one, mul_zero, add_zero]
  have hinnerLt : inner ℝ
      (modelPolarPoint curvature firstRadius first)
      (modelPolarPoint curvature lastRadius
        (rotateOrthonormalDirection first orthogonal lastAngle)) <
      inner ℝ
      (modelPolarPoint curvature firstRadius first)
      (modelPolarPoint curvature lastRadius
        (rotateOrthonormalDirection first orthogonal firstAngle)) := by
    rw [hinner lastAngle, hinner firstAngle]
    nlinarith [mul_pos hfirstSin hlastSin]
  have hfirstRotated := rotateOrthonormalDirection_norm
    hfirstUnit horthogonalUnit horthogonal firstAngle
  have hlastRotated := rotateOrthonormalDirection_norm
    hfirstUnit horthogonalUnit horthogonal lastAngle
  have hfirstMem := modelPolarPoint_inner_mem_Icc curvature
    firstRadius lastRadius first
      (rotateOrthonormalDirection first orthogonal firstAngle)
      hfirstUnit hfirstRotated
  have hlastMem := modelPolarPoint_inner_mem_Icc curvature
    firstRadius lastRadius first
      (rotateOrthonormalDirection first orthogonal lastAngle)
      hfirstUnit hlastRotated
  have harccos := Real.arccos_lt_arccos hlastMem.1 hinnerLt hfirstMem.2
  unfold modelHingeDistance modelHingeAngle
  exact (div_lt_div_iff_of_pos_right hsqrt).2 harccos

theorem exists_modelHingeDirection_of_side_bounds
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature firstRadius lastRadius opposite : ℝ}
    (first orthogonal : V)
    (hcurvature : 0 < curvature)
    (hfirstUnit : ‖first‖ = 1) (horthogonalUnit : ‖orthogonal‖ = 1)
    (horthogonal : inner ℝ first orthogonal = 0)
    (hfirstRadius : 0 ≤ firstRadius) (hlastRadius : 0 ≤ lastRadius)
    (hfirstBound : firstRadius ≤ Real.pi / Real.sqrt curvature)
    (hlastBound : lastRadius ≤ Real.pi / Real.sqrt curvature)
    (hsumBound : firstRadius + lastRadius ≤ Real.pi / Real.sqrt curvature)
    (hlower : |lastRadius - firstRadius| ≤ opposite)
    (hupper : opposite ≤ firstRadius + lastRadius) :
    ∃ angle ∈ Icc (0 : ℝ) Real.pi,
      ‖rotateOrthonormalDirection first orthogonal angle‖ = 1 ∧
      modelHingeDistance curvature firstRadius lastRadius first
        (rotateOrthonormalDirection first orthogonal angle) = opposite := by
  let distance : ℝ → ℝ := fun angle => modelHingeDistance curvature
    firstRadius lastRadius first
      (rotateOrthonormalDirection first orthogonal angle)
  have hzero : distance 0 = |lastRadius - firstRadius| := by
    dsimp only [distance]
    rw [rotateOrthonormalDirection_zero]
    exact modelHingeDistance_same first hcurvature hfirstUnit
      hfirstRadius hlastRadius hfirstBound hlastBound
  have hpi : distance Real.pi = firstRadius + lastRadius := by
    dsimp only [distance]
    rw [rotateOrthonormalDirection_pi]
    exact modelHingeDistance_antipodal first hcurvature hfirstUnit
      hfirstRadius hlastRadius hsumBound
  have hopposite : opposite ∈ Icc (distance 0) (distance Real.pi) := by
    rw [hzero, hpi]
    exact ⟨hlower, hupper⟩
  obtain ⟨angle, hangle, hexact⟩ :=
    intermediate_value_Icc Real.pi_pos.le
      (modelHingeDistance_rotateOrthonormalDirection_continuous curvature
        firstRadius lastRadius first orthogonal).continuousOn hopposite
  exact ⟨angle, hangle,
    rotateOrthonormalDirection_norm hfirstUnit horthogonalUnit horthogonal angle,
    hexact⟩

omit [CompleteSpace E] [Nonempty N] in
theorem exists_unit_expMap_vector_total
    (hdim : 2 ≤ Module.finrank ℝ E) (first second : N) :
    ∃ direction : TangentSpace I first,
      ‖direction‖ = 1 ∧
      expMap (I := I) (M := N) first
        ((dist first second) • direction) = second := by
  by_cases hfirstSecond : first = second
  · subst second
    letI : FiniteDimensional ℝ (TangentSpace I first) := by
      change FiniteDimensional ℝ E
      infer_instance
    have hdimTangent : 0 < Module.finrank ℝ (TangentSpace I first) := by
      change 0 < Module.finrank ℝ E
      omega
    letI : Nontrivial (TangentSpace I first) :=
      Module.finrank_pos_iff.mp hdimTangent
    obtain ⟨direction, hdirection⟩ :=
      exists_norm_eq (TangentSpace I first) zero_le_one
    refine ⟨direction, hdirection, ?_⟩
    rw [dist_self, zero_smul, expMap_zero]
  · exact exists_unit_expMap_vector (I := I) first second hfirstSecond

theorem modelHingeDistance_cosineLaw
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature firstRadius lastRadius opposite : ℝ}
    {first last : V}
    (hcurvature : 0 < curvature)
    (hfirstUnit : ‖first‖ = 1) (hlastUnit : ‖last‖ = 1)
    (hexact : modelHingeDistance curvature firstRadius lastRadius first last =
      opposite) :
    Real.cos (Real.sqrt curvature * opposite) =
      Real.cos (Real.sqrt curvature * firstRadius) *
          Real.cos (Real.sqrt curvature * lastRadius) +
        Real.sin (Real.sqrt curvature * firstRadius) *
          Real.sin (Real.sqrt curvature * lastRadius) *
            Real.cos (InnerProductGeometry.angle first last) := by
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hcentral : modelHingeAngle curvature firstRadius lastRadius first last =
      Real.sqrt curvature * opposite := by
    unfold modelHingeDistance at hexact
    apply (div_eq_iff hsqrt.ne').mp at hexact
    simpa only [mul_comm] using hexact
  have hmem := modelPolarPoint_inner_mem_Icc curvature firstRadius lastRadius
    first last hfirstUnit hlastUnit
  have hcos := congrArg Real.cos hcentral
  unfold modelHingeAngle at hcos
  rw [Real.cos_arccos hmem.1 hmem.2, modelPolarPoint_inner,
    InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
      hfirstUnit hlastUnit] at hcos
  exact hcos.symm

theorem sphericalAlexandrovSnap_angle_le
    {A B C D E alpha beta gamma delta : ℝ}
    (hA : 0 < A) (hApi : A < Real.pi)
    (hB : 0 < B) (hBpi : B < Real.pi)
    (hABpi : A + B < Real.pi)
    (hC : 0 < C) (hCpi : C < Real.pi)
    (hD : 0 < D) (hDpi : D < Real.pi)
    (halpha : alpha ∈ Icc (0 : ℝ) Real.pi)
    (hbeta : beta ∈ Icc (0 : ℝ) Real.pi)
    (hgamma : gamma ∈ Icc (0 : ℝ) Real.pi)
    (hdelta : delta ∈ Icc (0 : ℝ) Real.pi)
    (hangleSum : alpha + beta ≤ Real.pi)
    (hcosC : Real.cos C = Real.cos A * Real.cos D +
      Real.sin A * Real.sin D * Real.cos alpha)
    (hcosD : Real.cos D = Real.cos A * Real.cos C +
      Real.sin A * Real.sin C * Real.cos gamma)
    (hcosEAtQ : Real.cos E = Real.cos B * Real.cos D +
      Real.sin B * Real.sin D * Real.cos beta)
    (hcosEAtP : Real.cos E = Real.cos (A + B) * Real.cos C +
      Real.sin (A + B) * Real.sin C * Real.cos delta) :
    delta ≤ gamma := by
  have hsinB : 0 < Real.sin B :=
    Real.sin_pos_of_pos_of_lt_pi hB hBpi
  have hsinA : 0 < Real.sin A :=
    Real.sin_pos_of_pos_of_lt_pi hA hApi
  have hsinD : 0 < Real.sin D :=
    Real.sin_pos_of_pos_of_lt_pi hD hDpi
  have hsinAB : 0 < Real.sin (A + B) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) hABpi
  have hsinC : 0 < Real.sin C :=
    Real.sin_pos_of_pos_of_lt_pi hC hCpi
  have hcosExtension :
      Real.cos (A + B) * Real.cos C +
          Real.sin (A + B) * Real.sin C * Real.cos gamma =
        Real.cos B * Real.cos D -
          Real.sin B * Real.sin D * Real.cos alpha := by
    rw [Real.cos_add, Real.sin_add]
    have haux : -Real.sin A * Real.cos C +
        Real.cos A * Real.sin C * Real.cos gamma =
          -Real.sin D * Real.cos alpha := by
      apply (mul_left_cancel₀ hsinA.ne')
      calc
        Real.sin A * (-Real.sin A * Real.cos C +
            Real.cos A * Real.sin C * Real.cos gamma) =
            Real.cos A * (Real.cos A * Real.cos C +
              Real.sin A * Real.sin C * Real.cos gamma) - Real.cos C := by
                have htrig := congrArg (fun value : ℝ => value * Real.cos C)
                  (Real.sin_sq_add_cos_sq A)
                ring_nf at htrig ⊢
                linarith
        _ = Real.cos A * Real.cos D - Real.cos C := by rw [← hcosD]
        _ = -Real.sin A * Real.sin D * Real.cos alpha := by rw [hcosC]; ring
        _ = Real.sin A * (-Real.sin D * Real.cos alpha) := by ring
    rw [show
      (Real.cos A * Real.cos B - Real.sin A * Real.sin B) * Real.cos C +
          (Real.sin A * Real.cos B + Real.cos A * Real.sin B) *
            Real.sin C * Real.cos gamma =
        Real.cos B *
            (Real.cos A * Real.cos C + Real.sin A * Real.sin C * Real.cos gamma) +
          Real.sin B *
            (-Real.sin A * Real.cos C + Real.cos A * Real.sin C * Real.cos gamma)
        by ring]
    rw [← hcosD, haux]
    ring
  have hbetaLe : beta ≤ Real.pi - alpha := by linarith
  have hcosOrder : -Real.cos alpha ≤ Real.cos beta := by
    have horder := Real.cos_le_cos_of_nonneg_of_le_pi
      hbeta.1 (by linarith [halpha.1]) hbetaLe
    rw [Real.cos_pi_sub] at horder
    exact horder
  have hcomparison :
      Real.cos (A + B) * Real.cos C +
          Real.sin (A + B) * Real.sin C * Real.cos gamma ≤
        Real.cos E := by
    rw [hcosExtension, hcosEAtQ]
    nlinarith [mul_pos hsinB hsinD]
  have hcosGammaDelta : Real.cos gamma ≤ Real.cos delta := by
    rw [hcosEAtP] at hcomparison
    nlinarith [mul_pos hsinAB hsinC]
  exact (Real.strictAntiOn_cos.le_iff_ge hgamma hdelta).mp hcosGammaDelta

theorem modelHingeDistance_snap_angle_le
    {Vα Vβ Vγ Vδ : Type*}
    [NormedAddCommGroup Vα] [InnerProductSpace ℝ Vα]
    [NormedAddCommGroup Vβ] [InnerProductSpace ℝ Vβ]
    [NormedAddCommGroup Vγ] [InnerProductSpace ℝ Vγ]
    [NormedAddCommGroup Vδ] [InnerProductSpace ℝ Vδ]
    {curvature a b c d e : ℝ}
    {alphaFirst alphaLast : Vα} {betaFirst betaLast : Vβ}
    {gammaFirst gammaLast : Vγ} {deltaFirst deltaLast : Vδ}
    (hcurvature : 0 < curvature)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (habBound : a + b < Real.pi / Real.sqrt curvature)
    (hcBound : c < Real.pi / Real.sqrt curvature)
    (hdBound : d < Real.pi / Real.sqrt curvature)
    (halphaFirst : ‖alphaFirst‖ = 1) (halphaLast : ‖alphaLast‖ = 1)
    (hbetaFirst : ‖betaFirst‖ = 1) (hbetaLast : ‖betaLast‖ = 1)
    (hgammaFirst : ‖gammaFirst‖ = 1) (hgammaLast : ‖gammaLast‖ = 1)
    (hdeltaFirst : ‖deltaFirst‖ = 1) (hdeltaLast : ‖deltaLast‖ = 1)
    (halphaExact : modelHingeDistance curvature a d alphaFirst alphaLast = c)
    (hgammaExact : modelHingeDistance curvature a c gammaFirst gammaLast = d)
    (hbetaExact : modelHingeDistance curvature b d betaFirst betaLast = e)
    (hdeltaExact : modelHingeDistance curvature (a + b) c deltaFirst deltaLast = e)
    (hangleSum : InnerProductGeometry.angle alphaFirst alphaLast +
      InnerProductGeometry.angle betaFirst betaLast ≤ Real.pi) :
    InnerProductGeometry.angle deltaFirst deltaLast ≤
      InnerProductGeometry.angle gammaFirst gammaLast := by
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hAB : Real.sqrt curvature * a + Real.sqrt curvature * b < Real.pi := by
    have := (lt_div_iff₀ hsqrt).mp habBound
    nlinarith
  have hApi : Real.sqrt curvature * a < Real.pi := by
    nlinarith [mul_pos hsqrt hb]
  have hBpi : Real.sqrt curvature * b < Real.pi := by
    nlinarith [mul_pos hsqrt ha]
  have hCpi : Real.sqrt curvature * c < Real.pi := by
    simpa only [mul_comm] using (lt_div_iff₀ hsqrt).mp hcBound
  have hDpi : Real.sqrt curvature * d < Real.pi := by
    simpa only [mul_comm] using (lt_div_iff₀ hsqrt).mp hdBound
  have hcosC := modelHingeDistance_cosineLaw hcurvature
    halphaFirst halphaLast halphaExact
  have hcosD := modelHingeDistance_cosineLaw hcurvature
    hgammaFirst hgammaLast hgammaExact
  have hcosEAtQ := modelHingeDistance_cosineLaw hcurvature
    hbetaFirst hbetaLast hbetaExact
  have hcosEAtP := modelHingeDistance_cosineLaw hcurvature
    hdeltaFirst hdeltaLast hdeltaExact
  apply sphericalAlexandrovSnap_angle_le
    (A := Real.sqrt curvature * a) (B := Real.sqrt curvature * b)
    (C := Real.sqrt curvature * c) (D := Real.sqrt curvature * d)
    (E := Real.sqrt curvature * e)
    (alpha := InnerProductGeometry.angle alphaFirst alphaLast)
    (beta := InnerProductGeometry.angle betaFirst betaLast)
    (gamma := InnerProductGeometry.angle gammaFirst gammaLast)
    (delta := InnerProductGeometry.angle deltaFirst deltaLast)
  · positivity
  · exact hApi
  · positivity
  · exact hBpi
  · exact hAB
  · positivity
  · exact hCpi
  · positivity
  · exact hDpi
  · exact ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩
  · exact ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩
  · exact ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩
  · exact ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩
  · exact hangleSum
  · exact hcosC
  · exact hcosD
  · exact hcosEAtQ
  · simpa only [mul_add] using hcosEAtP

theorem sphericalAlexandrovSnap_angle_lt
    {A B C D E alpha beta gamma delta : ℝ}
    (hA : 0 < A) (hApi : A < Real.pi)
    (hB : 0 < B) (hBpi : B < Real.pi)
    (hABpi : A + B < Real.pi)
    (hC : 0 < C) (hCpi : C < Real.pi)
    (hD : 0 < D) (hDpi : D < Real.pi)
    (halpha : alpha ∈ Icc (0 : ℝ) Real.pi)
    (hbeta : beta ∈ Icc (0 : ℝ) Real.pi)
    (hgamma : gamma ∈ Icc (0 : ℝ) Real.pi)
    (hdelta : delta ∈ Icc (0 : ℝ) Real.pi)
    (hangleSum : alpha + beta < Real.pi)
    (hcosC : Real.cos C = Real.cos A * Real.cos D +
      Real.sin A * Real.sin D * Real.cos alpha)
    (hcosD : Real.cos D = Real.cos A * Real.cos C +
      Real.sin A * Real.sin C * Real.cos gamma)
    (hcosEAtQ : Real.cos E = Real.cos B * Real.cos D +
      Real.sin B * Real.sin D * Real.cos beta)
    (hcosEAtP : Real.cos E = Real.cos (A + B) * Real.cos C +
      Real.sin (A + B) * Real.sin C * Real.cos delta) :
    delta < gamma := by
  have hsinB : 0 < Real.sin B :=
    Real.sin_pos_of_pos_of_lt_pi hB hBpi
  have hsinA : 0 < Real.sin A :=
    Real.sin_pos_of_pos_of_lt_pi hA hApi
  have hsinD : 0 < Real.sin D :=
    Real.sin_pos_of_pos_of_lt_pi hD hDpi
  have hsinAB : 0 < Real.sin (A + B) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) hABpi
  have hsinC : 0 < Real.sin C :=
    Real.sin_pos_of_pos_of_lt_pi hC hCpi
  have hcosExtension :
      Real.cos (A + B) * Real.cos C +
          Real.sin (A + B) * Real.sin C * Real.cos gamma =
        Real.cos B * Real.cos D -
          Real.sin B * Real.sin D * Real.cos alpha := by
    rw [Real.cos_add, Real.sin_add]
    have haux : -Real.sin A * Real.cos C +
        Real.cos A * Real.sin C * Real.cos gamma =
          -Real.sin D * Real.cos alpha := by
      apply (mul_left_cancel₀ hsinA.ne')
      calc
        Real.sin A * (-Real.sin A * Real.cos C +
            Real.cos A * Real.sin C * Real.cos gamma) =
            Real.cos A * (Real.cos A * Real.cos C +
              Real.sin A * Real.sin C * Real.cos gamma) - Real.cos C := by
                have htrig := congrArg (fun value : ℝ => value * Real.cos C)
                  (Real.sin_sq_add_cos_sq A)
                ring_nf at htrig ⊢
                linarith
        _ = Real.cos A * Real.cos D - Real.cos C := by rw [← hcosD]
        _ = -Real.sin A * Real.sin D * Real.cos alpha := by rw [hcosC]; ring
        _ = Real.sin A * (-Real.sin D * Real.cos alpha) := by ring
    rw [show
      (Real.cos A * Real.cos B - Real.sin A * Real.sin B) * Real.cos C +
          (Real.sin A * Real.cos B + Real.cos A * Real.sin B) *
            Real.sin C * Real.cos gamma =
        Real.cos B *
            (Real.cos A * Real.cos C + Real.sin A * Real.sin C * Real.cos gamma) +
          Real.sin B *
            (-Real.sin A * Real.cos C + Real.cos A * Real.sin C * Real.cos gamma)
        by ring]
    rw [← hcosD, haux]
    ring
  have hbetaLt : beta < Real.pi - alpha := by linarith
  have hcosOrder : -Real.cos alpha < Real.cos beta := by
    have horder := Real.cos_lt_cos_of_nonneg_of_le_pi
      hbeta.1 (by linarith [halpha.1]) hbetaLt
    rw [Real.cos_pi_sub] at horder
    exact horder
  have hcomparison :
      Real.cos (A + B) * Real.cos C +
          Real.sin (A + B) * Real.sin C * Real.cos gamma <
        Real.cos E := by
    rw [hcosExtension, hcosEAtQ]
    nlinarith [mul_pos hsinB hsinD]
  have hcosGammaDelta : Real.cos gamma < Real.cos delta := by
    rw [hcosEAtP] at hcomparison
    nlinarith [mul_pos hsinAB hsinC]
  exact (Real.strictAntiOn_cos.lt_iff_gt hgamma hdelta).mp hcosGammaDelta

theorem modelHingeDistance_snap_angle_lt
    {Vα Vβ Vγ Vδ : Type*}
    [NormedAddCommGroup Vα] [InnerProductSpace ℝ Vα]
    [NormedAddCommGroup Vβ] [InnerProductSpace ℝ Vβ]
    [NormedAddCommGroup Vγ] [InnerProductSpace ℝ Vγ]
    [NormedAddCommGroup Vδ] [InnerProductSpace ℝ Vδ]
    {curvature a b c d e : ℝ}
    {alphaFirst alphaLast : Vα} {betaFirst betaLast : Vβ}
    {gammaFirst gammaLast : Vγ} {deltaFirst deltaLast : Vδ}
    (hcurvature : 0 < curvature)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (habBound : a + b < Real.pi / Real.sqrt curvature)
    (hcBound : c < Real.pi / Real.sqrt curvature)
    (hdBound : d < Real.pi / Real.sqrt curvature)
    (halphaFirst : ‖alphaFirst‖ = 1) (halphaLast : ‖alphaLast‖ = 1)
    (hbetaFirst : ‖betaFirst‖ = 1) (hbetaLast : ‖betaLast‖ = 1)
    (hgammaFirst : ‖gammaFirst‖ = 1) (hgammaLast : ‖gammaLast‖ = 1)
    (hdeltaFirst : ‖deltaFirst‖ = 1) (hdeltaLast : ‖deltaLast‖ = 1)
    (halphaExact : Submission.SphereTheorem.modelHingeDistance curvature a d
      alphaFirst alphaLast = c)
    (hgammaExact : Submission.SphereTheorem.modelHingeDistance curvature a c
      gammaFirst gammaLast = d)
    (hbetaExact : Submission.SphereTheorem.modelHingeDistance curvature b d
      betaFirst betaLast = e)
    (hdeltaExact : Submission.SphereTheorem.modelHingeDistance curvature (a + b) c
      deltaFirst deltaLast = e)
    (hangleSum : InnerProductGeometry.angle alphaFirst alphaLast +
      InnerProductGeometry.angle betaFirst betaLast < Real.pi) :
    InnerProductGeometry.angle deltaFirst deltaLast <
      InnerProductGeometry.angle gammaFirst gammaLast := by
  open Submission.SphereTheorem in
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hAB : Real.sqrt curvature * a + Real.sqrt curvature * b < Real.pi := by
    have := (lt_div_iff₀ hsqrt).mp habBound
    nlinarith
  have hApi : Real.sqrt curvature * a < Real.pi := by
    nlinarith [mul_pos hsqrt hb]
  have hBpi : Real.sqrt curvature * b < Real.pi := by
    nlinarith [mul_pos hsqrt ha]
  have hCpi : Real.sqrt curvature * c < Real.pi := by
    simpa only [mul_comm] using (lt_div_iff₀ hsqrt).mp hcBound
  have hDpi : Real.sqrt curvature * d < Real.pi := by
    simpa only [mul_comm] using (lt_div_iff₀ hsqrt).mp hdBound
  have hcosC := Submission.SphereTheorem.modelHingeDistance_cosineLaw hcurvature
    halphaFirst halphaLast halphaExact
  have hcosD := Submission.SphereTheorem.modelHingeDistance_cosineLaw hcurvature
    hgammaFirst hgammaLast hgammaExact
  have hcosEAtQ := Submission.SphereTheorem.modelHingeDistance_cosineLaw hcurvature
    hbetaFirst hbetaLast hbetaExact
  have hcosEAtP := Submission.SphereTheorem.modelHingeDistance_cosineLaw hcurvature
    hdeltaFirst hdeltaLast hdeltaExact
  apply sphericalAlexandrovSnap_angle_lt
    (A := Real.sqrt curvature * a) (B := Real.sqrt curvature * b)
    (C := Real.sqrt curvature * c) (D := Real.sqrt curvature * d)
    (E := Real.sqrt curvature * e)
    (alpha := InnerProductGeometry.angle alphaFirst alphaLast)
    (beta := InnerProductGeometry.angle betaFirst betaLast)
    (gamma := InnerProductGeometry.angle gammaFirst gammaLast)
    (delta := InnerProductGeometry.angle deltaFirst deltaLast)
  · positivity
  · exact hApi
  · positivity
  · exact hBpi
  · exact hAB
  · positivity
  · exact hCpi
  · positivity
  · exact hDpi
  · exact ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩
  · exact ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩
  · exact ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩
  · exact ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩
  · exact hangleSum
  · exact hcosC
  · exact hcosD
  · exact hcosEAtQ
  · simpa only [mul_add] using hcosEAtP
structure ExactSphericalComparisonTriangle
    (curvature : ℝ) (first second third : N)
    (triangle : OrientedMinimizingMetricTriangle first second third) where
  curvature_positive : 0 < curvature
  firstDirection : TangentSpace I first
  thirdDirection : TangentSpace I first
  modelThirdDirection : TangentSpace I first
  first_unit : ‖firstDirection‖ = 1
  third_unit : ‖thirdDirection‖ = 1
  modelThird_unit : ‖modelThirdDirection‖ = 1
  first_endpoint : expMap (I := I) (M := N) first
    ((dist first second) • firstDirection) = second
  third_endpoint : expMap (I := I) (M := N) first
    ((dist first third) • thirdDirection) = third
  first_radius_bound :
    dist first second < Real.pi / 2 / Real.sqrt curvature
  third_radius_bound :
    dist first third < Real.pi / 2 / Real.sqrt curvature
  perimeter_bound : dist first second + dist second third + dist third first <
    2 * Real.pi / Real.sqrt curvature
  opposite_exact : modelHingeDistance curvature
    (dist first second) (dist first third) firstDirection modelThirdDirection =
      dist second third
  angle_le : modelHingeAngle curvature
    (dist first second) (dist first third) firstDirection modelThirdDirection ≤
      modelHingeAngle curvature
        (dist first second) (dist first third) firstDirection thirdDirection

omit [CompleteSpace E] [Nonempty N] [IsRiemannianManifold I N] in
theorem ExactSphericalComparisonTriangle.includedAngle_le
    {curvature : ℝ} {first second third : N}
    {triangle : OrientedMinimizingMetricTriangle first second third}
    (comparison : ExactSphericalComparisonTriangle (I := I)
      curvature first second third triangle)
    (hfirstSecond : first ≠ second) (hfirstThird : first ≠ third) :
    InnerProductGeometry.angle comparison.firstDirection
        comparison.modelThirdDirection ≤
      InnerProductGeometry.angle comparison.firstDirection
        comparison.thirdDirection := by
  have hsqrt : 0 < Real.sqrt curvature :=
    Real.sqrt_pos.2 comparison.curvature_positive
  have hfirstPositive : 0 < dist first second := dist_pos.mpr hfirstSecond
  have hthirdPositive : 0 < dist first third := dist_pos.mpr hfirstThird
  have hfirstAnglePositive :
      0 < Real.sqrt curvature * dist first second :=
    mul_pos hsqrt hfirstPositive
  have hthirdAnglePositive :
      0 < Real.sqrt curvature * dist first third :=
    mul_pos hsqrt hthirdPositive
  have hfirstAnglePi : Real.sqrt curvature * dist first second < Real.pi := by
    have hhalf := (lt_div_iff₀ hsqrt).mp comparison.first_radius_bound
    nlinarith [Real.pi_pos]
  have hthirdAnglePi : Real.sqrt curvature * dist first third < Real.pi := by
    have hhalf := (lt_div_iff₀ hsqrt).mp comparison.third_radius_bound
    nlinarith [Real.pi_pos]
  have hfirstSin : 0 < Real.sin (Real.sqrt curvature * dist first second) :=
    Real.sin_pos_of_pos_of_lt_pi hfirstAnglePositive hfirstAnglePi
  have hthirdSin : 0 < Real.sin (Real.sqrt curvature * dist first third) :=
    Real.sin_pos_of_pos_of_lt_pi hthirdAnglePositive hthirdAnglePi
  have hmodelMem := modelPolarPoint_inner_mem_Icc curvature
    (dist first second) (dist first third) comparison.firstDirection
      comparison.modelThirdDirection comparison.first_unit
        comparison.modelThird_unit
  have hactualMem := modelPolarPoint_inner_mem_Icc curvature
    (dist first second) (dist first third) comparison.firstDirection
      comparison.thirdDirection comparison.first_unit comparison.third_unit
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (modelHingeAngle_nonneg curvature (dist first second) (dist first third)
      comparison.firstDirection comparison.modelThirdDirection)
    (modelHingeAngle_le_pi curvature (dist first second) (dist first third)
      comparison.firstDirection comparison.thirdDirection)
    comparison.angle_le
  unfold modelHingeAngle at hcos
  rw [Real.cos_arccos hactualMem.1 hactualMem.2,
    Real.cos_arccos hmodelMem.1 hmodelMem.2,
    modelPolarPoint_inner, modelPolarPoint_inner] at hcos
  have hinner : inner ℝ comparison.firstDirection comparison.thirdDirection ≤
      inner ℝ comparison.firstDirection comparison.modelThirdDirection := by
    nlinarith [mul_pos hfirstSin hthirdSin]
  rw [← arccos_inner_eq_angle_of_norm_eq_one comparison.first_unit
      comparison.modelThird_unit,
    ← arccos_inner_eq_angle_of_norm_eq_one comparison.first_unit
      comparison.third_unit]
  exact Real.arccos_le_arccos hinner

omit [CompleteSpace E] [Nonempty N] [IsRiemannianManifold I N] in
theorem ExactSphericalComparisonTriangle.comparisonAngle_sum_le_pi_of_straight
    {curvature : ℝ} {first middle last other : N}
    {alphaTriangle : OrientedMinimizingMetricTriangle middle first other}
    {betaTriangle : OrientedMinimizingMetricTriangle middle last other}
    (alpha : ExactSphericalComparisonTriangle (I := I)
      curvature middle first other alphaTriangle)
    (beta : ExactSphericalComparisonTriangle (I := I)
      curvature middle last other betaTriangle)
    (straight : StraightMinimizingGeodesicEdgePair
      (I := I) first middle last)
    (middleOther : CoherentMinimizingGeodesicEdge (I := I) middle other)
    (hmiddleOther : middle ≠ other)
    (halphaFirst : alpha.firstDirection =
      straight.firstMiddle.reverse.unitForward)
    (halphaThird : alpha.thirdDirection = middleOther.unitForward)
    (hbetaFirst : beta.firstDirection = straight.middleLast.unitForward)
    (hbetaThird : beta.thirdDirection = middleOther.unitForward) :
    InnerProductGeometry.angle alpha.firstDirection alpha.modelThirdDirection +
        InnerProductGeometry.angle beta.firstDirection beta.modelThirdDirection ≤
      Real.pi := by
  have halpha := alpha.includedAngle_le straight.first_ne_middle.symm hmiddleOther
  have hbeta := beta.includedAngle_le straight.middle_ne_last hmiddleOther
  calc
    InnerProductGeometry.angle alpha.firstDirection alpha.modelThirdDirection +
          InnerProductGeometry.angle beta.firstDirection beta.modelThirdDirection ≤
        InnerProductGeometry.angle alpha.firstDirection alpha.thirdDirection +
          InnerProductGeometry.angle beta.firstDirection beta.thirdDirection :=
      add_le_add halpha hbeta
    _ = InnerProductGeometry.angle straight.firstMiddle.reverse.unitForward
          middleOther.unitForward +
        InnerProductGeometry.angle straight.middleLast.unitForward
          middleOther.unitForward := by
      rw [halphaFirst, halphaThird, hbetaFirst, hbetaThird]
    _ = Real.pi :=
      InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi
        middleOther.unitForward straight.angle_eq_pi

theorem ExactSphericalComparisonTriangle.alexandrovSnap_angle_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [Nonempty N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    {curvature : ℝ} {p q x y : N}
    {alphaTriangle : OrientedMinimizingMetricTriangle q p y}
    {betaTriangle : OrientedMinimizingMetricTriangle q x y}
    {gammaTriangle : OrientedMinimizingMetricTriangle p q y}
    {deltaTriangle : OrientedMinimizingMetricTriangle p x y}
    (alpha : ExactSphericalComparisonTriangle (I := I)
      curvature q p y alphaTriangle)
    (beta : ExactSphericalComparisonTriangle (I := I)
      curvature q x y betaTriangle)
    (gamma : ExactSphericalComparisonTriangle (I := I)
      curvature p q y gammaTriangle)
    (delta : ExactSphericalComparisonTriangle (I := I)
      curvature p x y deltaTriangle)
    (hpq : p ≠ q) (hqx : q ≠ x) (hpy : p ≠ y) (hqy : q ≠ y)
    (hpx : dist p x = dist p q + dist q x)
    (hpxBound : dist p q + dist q x < Real.pi / Real.sqrt curvature)
    (hpyBound : dist p y < Real.pi / Real.sqrt curvature)
    (hqyBound : dist q y < Real.pi / Real.sqrt curvature)
    (hangleSum :
      InnerProductGeometry.angle alpha.firstDirection alpha.modelThirdDirection +
        InnerProductGeometry.angle beta.firstDirection beta.modelThirdDirection ≤
          Real.pi) :
    InnerProductGeometry.angle delta.firstDirection delta.modelThirdDirection ≤
      InnerProductGeometry.angle gamma.firstDirection gamma.modelThirdDirection := by
  apply modelHingeDistance_snap_angle_le alpha.curvature_positive
    (dist_pos.mpr hpq) (dist_pos.mpr hqx) (dist_pos.mpr hpy) (dist_pos.mpr hqy)
    hpxBound hpyBound hqyBound
    alpha.first_unit alpha.modelThird_unit beta.first_unit beta.modelThird_unit
    gamma.first_unit gamma.modelThird_unit delta.first_unit delta.modelThird_unit
  · simpa only [dist_comm q p] using alpha.opposite_exact
  · exact gamma.opposite_exact
  · exact beta.opposite_exact
  · rw [← hpx]
    exact delta.opposite_exact
  · exact hangleSum

theorem ExactSphericalComparisonTriangle.alexandrovSnap_angle_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [Nonempty N] [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    {curvature : ℝ} {p q x y : N}
    {alphaTriangle : OrientedMinimizingMetricTriangle q p y}
    {betaTriangle : OrientedMinimizingMetricTriangle q x y}
    {gammaTriangle : OrientedMinimizingMetricTriangle p q y}
    {deltaTriangle : OrientedMinimizingMetricTriangle p x y}
    (alpha : ExactSphericalComparisonTriangle (I := I)
      curvature q p y alphaTriangle)
    (beta : ExactSphericalComparisonTriangle (I := I)
      curvature q x y betaTriangle)
    (gamma : ExactSphericalComparisonTriangle (I := I)
      curvature p q y gammaTriangle)
    (delta : ExactSphericalComparisonTriangle (I := I)
      curvature p x y deltaTriangle)
    (hpq : p ≠ q) (hqx : q ≠ x) (hpy : p ≠ y) (hqy : q ≠ y)
    (hpx : dist p x = dist p q + dist q x)
    (hpxBound : dist p q + dist q x < Real.pi / Real.sqrt curvature)
    (hpyBound : dist p y < Real.pi / Real.sqrt curvature)
    (hqyBound : dist q y < Real.pi / Real.sqrt curvature)
    (hangleSum :
      InnerProductGeometry.angle alpha.firstDirection alpha.modelThirdDirection +
        InnerProductGeometry.angle beta.firstDirection beta.modelThirdDirection <
          Real.pi) :
    InnerProductGeometry.angle delta.firstDirection delta.modelThirdDirection <
      InnerProductGeometry.angle gamma.firstDirection gamma.modelThirdDirection := by
  apply modelHingeDistance_snap_angle_lt alpha.curvature_positive
    (dist_pos.mpr hpq) (dist_pos.mpr hqx) (dist_pos.mpr hpy) (dist_pos.mpr hqy)
    hpxBound hpyBound hqyBound
    alpha.first_unit alpha.modelThird_unit beta.first_unit beta.modelThird_unit
    gamma.first_unit gamma.modelThird_unit delta.first_unit delta.modelThird_unit
  · simpa only [dist_comm q p] using alpha.opposite_exact
  · exact gamma.opposite_exact
  · exact beta.opposite_exact
  · rw [← hpx]
    exact delta.opposite_exact
  · exact hangleSum
set_option maxHeartbeats 6000000 in
theorem exists_exactSphericalComparisonTriangle_of_directions
    [RegularSpace N] [SigmaCompactSpace N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {first second third : N}
    (triangle : OrientedMinimizingMetricTriangle first second third)
    (firstDirection thirdDirection : TangentSpace I first)
    (hfirstUnit : ‖firstDirection‖ = 1)
    (hthirdUnit : ‖thirdDirection‖ = 1)
    (hfirstEndpoint : expMap (I := I) (M := N) first
      ((dist first second) • firstDirection) = second)
    (hthirdEndpoint : expMap (I := I) (M := N) first
      ((dist first third) • thirdDirection) = third)
    (hfirstBound : dist first second < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hthirdBound : dist first third < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hperimeter : dist first second + dist second third + dist third first <
      2 * Real.pi / Real.sqrt (pinchingConstant (I := I) hdim cov htor)) :
    ∃ comparison : ExactSphericalComparisonTriangle (I := I)
        (pinchingConstant (I := I) hdim cov htor)
        first second third triangle,
      comparison.firstDirection = firstDirection ∧
        comparison.thirdDirection = thirdDirection := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  change dist first second < Real.pi / 2 / Real.sqrt curvature at hfirstBound
  change dist first third < Real.pi / 2 / Real.sqrt curvature at hthirdBound
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  by_cases hfirstZero : dist first second = 0
  · have hfirstSecond : first = second := dist_eq_zero.mp hfirstZero
    have hopposite : dist second third = dist first third := by
      rw [← hfirstSecond]
    refine ⟨{
      curvature_positive := hcurvature
      firstDirection := firstDirection
      thirdDirection := thirdDirection
      modelThirdDirection := thirdDirection
      first_unit := hfirstUnit
      third_unit := hthirdUnit
      modelThird_unit := hthirdUnit
      first_endpoint := hfirstEndpoint
      third_endpoint := hthirdEndpoint
      first_radius_bound := hfirstBound
      third_radius_bound := hthirdBound
      perimeter_bound := hperimeter
      opposite_exact := ?_
      angle_le := le_rfl }, rfl, rfl⟩
    rw [hfirstZero, modelHingeDistance_zero_left firstDirection thirdDirection
      hcurvature hthirdUnit dist_nonneg]
    · exact hopposite.symm
    · exact hthirdBound.le.trans <| by
        apply (div_le_div_iff_of_pos_right hsqrt).2
        linarith [Real.pi_pos]
  · by_cases hthirdZero : dist first third = 0
    · have hfirstThird : first = third := dist_eq_zero.mp hthirdZero
      have hopposite : dist second third = dist first second := by
        rw [← hfirstThird, dist_comm]
      refine ⟨{
        curvature_positive := hcurvature
        firstDirection := firstDirection
        thirdDirection := thirdDirection
        modelThirdDirection := thirdDirection
        first_unit := hfirstUnit
        third_unit := hthirdUnit
        modelThird_unit := hthirdUnit
        first_endpoint := hfirstEndpoint
        third_endpoint := hthirdEndpoint
        first_radius_bound := hfirstBound
        third_radius_bound := hthirdBound
        perimeter_bound := hperimeter
        opposite_exact := ?_
        angle_le := le_rfl }, rfl, rfl⟩
      rw [hthirdZero, modelHingeDistance_zero_right firstDirection thirdDirection
        hcurvature hfirstUnit dist_nonneg]
      · exact hopposite.symm
      · exact hfirstBound.le.trans <| by
          apply (div_le_div_iff_of_pos_right hsqrt).2
          linarith [Real.pi_pos]
    · have hfirstPositive : 0 < dist first second :=
        lt_of_le_of_ne dist_nonneg (Ne.symm hfirstZero)
      have hthirdPositive : 0 < dist first third :=
        lt_of_le_of_ne dist_nonneg (Ne.symm hthirdZero)
      obtain ⟨orthogonal, horthogonalUnit, horthogonal⟩ :=
        exists_unit_orthogonal (I := I) hdim first firstDirection hfirstUnit
      have horthogonal' : inner ℝ firstDirection orthogonal = 0 := by
        rw [real_inner_comm, horthogonal]
      have hfirstDiameter : dist first second ≤ Real.pi / Real.sqrt curvature :=
        hfirstBound.le.trans <| by
          apply (div_le_div_iff_of_pos_right hsqrt).2
          linarith [Real.pi_pos]
      have hthirdDiameter : dist first third ≤ Real.pi / Real.sqrt curvature :=
        hthirdBound.le.trans <| by
          apply (div_le_div_iff_of_pos_right hsqrt).2
          linarith [Real.pi_pos]
      have hsum : dist first second + dist first third ≤
          Real.pi / Real.sqrt curvature := by
        have hsumStrict : dist first second + dist first third <
            2 * (Real.pi / 2 / Real.sqrt curvature) := by
          linarith
        calc
          dist first second + dist first third ≤
              2 * (Real.pi / 2 / Real.sqrt curvature) := hsumStrict.le
          _ = Real.pi / Real.sqrt curvature := by ring
      have hlower : |dist first third - dist first second| ≤ dist second third := by
        simpa only [dist_comm] using abs_dist_sub_le third second first
      have hupper : dist second third ≤ dist first second + dist first third := by
        simpa only [dist_comm] using dist_triangle second first third
      obtain ⟨angle, hangle, hmodelUnit, hexact⟩ :=
        exists_modelHingeDirection_of_side_bounds firstDirection orthogonal
          hcurvature hfirstUnit horthogonalUnit horthogonal'
          dist_nonneg dist_nonneg hfirstDiameter hthirdDiameter hsum hlower hupper
      let modelThirdDirection :=
        rotateOrthonormalDirection firstDirection orthogonal angle
      have hlocal := localWeakHingeDistanceInequality
        (I := I) hdim cov htor hmet hpinch first firstDirection thirdDirection
          (dist first second) (dist first third) hfirstUnit hthirdUnit
          hfirstPositive hthirdPositive hfirstBound hthirdBound
      rw [hfirstEndpoint, hthirdEndpoint] at hlocal
      have hmodelDistanceLe : modelHingeDistance curvature
          (dist first second) (dist first third) firstDirection
            modelThirdDirection ≤
          modelHingeDistance curvature
            (dist first second) (dist first third) firstDirection thirdDirection := by
        rw [show modelHingeDistance curvature
          (dist first second) (dist first third) firstDirection
            modelThirdDirection = dist second third by exact hexact]
        exact hlocal
      have hangleLe : modelHingeAngle curvature
          (dist first second) (dist first third) firstDirection
            modelThirdDirection ≤
          modelHingeAngle curvature
            (dist first second) (dist first third) firstDirection thirdDirection := by
        unfold modelHingeDistance at hmodelDistanceLe
        exact (div_le_div_iff_of_pos_right hsqrt).mp hmodelDistanceLe
      exact ⟨{
        curvature_positive := hcurvature
        firstDirection := firstDirection
        thirdDirection := thirdDirection
        modelThirdDirection := modelThirdDirection
        first_unit := hfirstUnit
        third_unit := hthirdUnit
        modelThird_unit := hmodelUnit
        first_endpoint := hfirstEndpoint
        third_endpoint := hthirdEndpoint
        first_radius_bound := hfirstBound
        third_radius_bound := hthirdBound
        perimeter_bound := hperimeter
        opposite_exact := hexact
        angle_le := hangleLe }, rfl, rfl⟩

set_option maxHeartbeats 6000000 in
theorem exists_exactSphericalComparisonTriangle
    [RegularSpace N] [SigmaCompactSpace N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {first second third : N}
    (triangle : OrientedMinimizingMetricTriangle first second third)
    (hfirstBound : dist first second < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hthirdBound : dist first third < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hperimeter : dist first second + dist second third + dist third first <
      2 * Real.pi / Real.sqrt (pinchingConstant (I := I) hdim cov htor)) :
    Nonempty (ExactSphericalComparisonTriangle (I := I)
      (pinchingConstant (I := I) hdim cov htor)
      first second third triangle) := by
  obtain ⟨firstDirection, hfirstUnit, hfirstEndpoint⟩ :=
    exists_unit_expMap_vector_total (I := I) hdim first second
  obtain ⟨thirdDirection, hthirdUnit, hthirdEndpoint⟩ :=
    exists_unit_expMap_vector_total (I := I) hdim first third
  obtain ⟨comparison, _, _⟩ :=
    exists_exactSphericalComparisonTriangle_of_directions (I := I)
    hdim cov htor hmet hpinch triangle firstDirection thirdDirection
      hfirstUnit hthirdUnit hfirstEndpoint hthirdEndpoint hfirstBound
        hthirdBound hperimeter
  exact ⟨comparison⟩

set_option maxHeartbeats 6000000 in
theorem exists_exactSphericalComparisonTriangle_of_coherent
    [RegularSpace N] [SigmaCompactSpace N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {first second third : N}
    (triangle : OrientedCoherentMinimizingGeodesicTriangle
      (I := I) first second third)
    (hfirstSecond : first ≠ second) (hfirstThird : first ≠ third)
    (hfirstBound : dist first second < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hthirdBound : dist first third < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hperimeter : dist first second + dist second third + dist third first <
      2 * Real.pi / Real.sqrt (pinchingConstant (I := I) hdim cov htor)) :
    ∃ comparison : ExactSphericalComparisonTriangle (I := I)
        (pinchingConstant (I := I) hdim cov htor)
        first second third triangle.toMetricTriangle,
      comparison.firstDirection = triangle.firstSecond.unitForward ∧
        comparison.thirdDirection = triangle.thirdFirst.reverse.unitForward := by
  apply exists_exactSphericalComparisonTriangle_of_directions (I := I)
    hdim cov htor hmet hpinch triangle.toMetricTriangle
      triangle.firstSecond.unitForward triangle.thirdFirst.reverse.unitForward
  · exact triangle.firstSecond.unitForward_norm hfirstSecond
  · exact triangle.thirdFirst.reverse.unitForward_norm hfirstThird
  · exact triangle.firstSecond.unitForward_endpoint hfirstSecond
  · exact triangle.thirdFirst.reverse.unitForward_endpoint hfirstThird
  · exact hfirstBound
  · exact hthirdBound
  · exact hperimeter

noncomputable def comparisonMeshRadius (curvature : ℝ) : ℝ :=
  Real.pi / 12 / Real.sqrt curvature

theorem comparisonMeshRadius_pos
    {curvature : ℝ} (hcurvature : 0 < curvature) :
    0 < comparisonMeshRadius curvature := by
  unfold comparisonMeshRadius
  positivity

theorem two_mul_comparisonMeshRadius_lt
    {curvature : ℝ} (hcurvature : 0 < curvature) :
    2 * comparisonMeshRadius curvature <
      Real.pi / 2 / Real.sqrt curvature := by
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  unfold comparisonMeshRadius
  rw [show 2 * (Real.pi / 12 / Real.sqrt curvature) =
    (Real.pi / 6) / Real.sqrt curvature by ring]
  exact (div_lt_div_iff_of_pos_right hsqrt).2 (by linarith [Real.pi_pos])

theorem six_mul_comparisonMeshRadius_lt
    {curvature : ℝ} (hcurvature : 0 < curvature) :
    6 * comparisonMeshRadius curvature <
      2 * Real.pi / Real.sqrt curvature := by
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  unfold comparisonMeshRadius
  rw [show 6 * (Real.pi / 12 / Real.sqrt curvature) =
    (Real.pi / 2) / Real.sqrt curvature by ring]
  exact (div_lt_div_iff_of_pos_right hsqrt).2 (by linarith [Real.pi_pos])

theorem dist_lt_two_mul_of_mem_ball
    {X : Type*} [PseudoMetricSpace X]
    {center first second : X} {bound : ℝ}
    (hfirst : first ∈ Metric.ball center bound)
    (hsecond : second ∈ Metric.ball center bound) :
    dist first second < 2 * bound := by
  rw [Metric.mem_ball] at hfirst hsecond
  calc
    dist first second ≤ dist first center + dist center second :=
      dist_triangle first center second
    _ < bound + bound := add_lt_add hfirst (by simpa only [dist_comm] using hsecond)
    _ = 2 * bound := by ring

theorem metricTriangle_bounds_of_mem_comparisonBall
    {X : Type*} [PseudoMetricSpace X]
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {center first second third : X}
    (hfirst : first ∈ Metric.ball center (comparisonMeshRadius curvature))
    (hsecond : second ∈ Metric.ball center (comparisonMeshRadius curvature))
    (hthird : third ∈ Metric.ball center (comparisonMeshRadius curvature)) :
    dist first second < Real.pi / 2 / Real.sqrt curvature ∧
      dist first third < Real.pi / 2 / Real.sqrt curvature ∧
      dist first second + dist second third + dist third first <
        2 * Real.pi / Real.sqrt curvature := by
  have hfirstSecond := dist_lt_two_mul_of_mem_ball hfirst hsecond
  have hfirstThird := dist_lt_two_mul_of_mem_ball hfirst hthird
  have hsecondThird := dist_lt_two_mul_of_mem_ball hsecond hthird
  have hthirdFirst := dist_lt_two_mul_of_mem_ball hthird hfirst
  have hside := two_mul_comparisonMeshRadius_lt hcurvature
  have hperimeter := six_mul_comparisonMeshRadius_lt hcurvature
  exact ⟨hfirstSecond.trans hside, hfirstThird.trans hside, by linarith⟩

omit [T2Space N] [CompactSpace N] [Nonempty N] in
theorem SharedMinimizingEdgeFanMesh.lowerTriangle_comparisonBounds
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {fan : ℝ × ℝ → N}
    (shared : SharedMinimizingEdgeFanMesh
      (comparisonMeshRadius curvature) fan)
    (row column : ℕ) (hrow : row < shared.mesh.count)
    (hcolumn : column < shared.mesh.count) :
    let lowerLeft := squareGridVertex fan shared.mesh.count row column
    let lowerRight := squareGridVertex fan shared.mesh.count (row + 1) column
    let upperRight :=
      squareGridVertex fan shared.mesh.count (row + 1) (column + 1)
    dist lowerLeft lowerRight < Real.pi / 2 / Real.sqrt curvature ∧
      dist lowerLeft upperRight < Real.pi / 2 / Real.sqrt curvature ∧
      dist lowerLeft lowerRight + dist lowerRight upperRight +
        dist upperRight lowerLeft < 2 * Real.pi / Real.sqrt curvature := by
  dsimp only
  apply metricTriangle_bounds_of_mem_comparisonBall hcurvature
  · exact (shared.mesh.lowerLeft row column hrow hcolumn).1
  · exact (shared.mesh.lowerRight row column hrow hcolumn).1
  · exact (shared.mesh.upperRight row column hrow hcolumn).1

omit [T2Space N] [CompactSpace N] [Nonempty N] in
theorem SharedMinimizingEdgeFanMesh.upperTriangle_comparisonBounds
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {fan : ℝ × ℝ → N}
    (shared : SharedMinimizingEdgeFanMesh
      (comparisonMeshRadius curvature) fan)
    (row column : ℕ) (hrow : row < shared.mesh.count)
    (hcolumn : column < shared.mesh.count) :
    let lowerLeft := squareGridVertex fan shared.mesh.count row column
    let upperRight :=
      squareGridVertex fan shared.mesh.count (row + 1) (column + 1)
    let upperLeft := squareGridVertex fan shared.mesh.count row (column + 1)
    dist lowerLeft upperRight < Real.pi / 2 / Real.sqrt curvature ∧
      dist lowerLeft upperLeft < Real.pi / 2 / Real.sqrt curvature ∧
      dist lowerLeft upperRight + dist upperRight upperLeft +
        dist upperLeft lowerLeft < 2 * Real.pi / Real.sqrt curvature := by
  dsimp only
  apply metricTriangle_bounds_of_mem_comparisonBall hcurvature
  · exact (shared.mesh.lowerLeft row column hrow hcolumn).1
  · exact (shared.mesh.upperRight row column hrow hcolumn).1
  · exact (shared.mesh.upperLeft row column hrow hcolumn).1

omit [CompleteSpace E] [Nonempty N] [IsRiemannianManifold I N] in
theorem SharedCoherentMinimizingGeodesicEdgeFanMesh.lowerTriangle_comparisonBounds
    {curvature : ℝ} {bound : ℝ} {fan : ℝ × ℝ → N}
    (shared : SharedCoherentMinimizingGeodesicEdgeFanMesh
      (I := I) bound fan)
    (hcurvature : 0 < curvature)
    (hbound : bound = comparisonMeshRadius curvature)
    (row column : ℕ) (hrow : row < shared.mesh.count)
    (hcolumn : column < shared.mesh.count) :
    let lowerLeft := squareGridVertex fan shared.mesh.count row column
    let lowerRight :=
      squareGridVertex fan shared.mesh.count (row + 1) column
    let upperRight :=
      squareGridVertex fan shared.mesh.count (row + 1) (column + 1)
    dist lowerLeft lowerRight < Real.pi / 2 / Real.sqrt curvature ∧
      dist lowerLeft upperRight < Real.pi / 2 / Real.sqrt curvature ∧
      dist lowerLeft lowerRight + dist lowerRight upperRight +
        dist upperRight lowerLeft < 2 * Real.pi / Real.sqrt curvature := by
  subst bound
  exact shared.toSharedMinimizingEdgeFanMesh.lowerTriangle_comparisonBounds
    hcurvature row column hrow hcolumn

omit [CompleteSpace E] [Nonempty N] [IsRiemannianManifold I N] in
theorem SharedCoherentMinimizingGeodesicEdgeFanMesh.upperTriangle_comparisonBounds
    {curvature : ℝ} {bound : ℝ} {fan : ℝ × ℝ → N}
    (shared : SharedCoherentMinimizingGeodesicEdgeFanMesh
      (I := I) bound fan)
    (hcurvature : 0 < curvature)
    (hbound : bound = comparisonMeshRadius curvature)
    (row column : ℕ) (hrow : row < shared.mesh.count)
    (hcolumn : column < shared.mesh.count) :
    let lowerLeft := squareGridVertex fan shared.mesh.count row column
    let upperRight :=
      squareGridVertex fan shared.mesh.count (row + 1) (column + 1)
    let upperLeft := squareGridVertex fan shared.mesh.count row (column + 1)
    dist lowerLeft upperRight < Real.pi / 2 / Real.sqrt curvature ∧
      dist lowerLeft upperLeft < Real.pi / 2 / Real.sqrt curvature ∧
      dist lowerLeft upperRight + dist upperRight upperLeft +
        dist upperLeft lowerLeft < 2 * Real.pi / Real.sqrt curvature := by
  subst bound
  exact shared.toSharedMinimizingEdgeFanMesh.upperTriangle_comparisonBounds
    hcurvature row column hrow hcolumn

set_option maxHeartbeats 6000000 in
theorem SharedMinimizingEdgeFanMesh.exists_lowerExactComparisonTriangle
    [RegularSpace N] [SigmaCompactSpace N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {fan : ℝ × ℝ → N}
    (shared : SharedMinimizingEdgeFanMesh
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor)) fan)
    (row column : ℕ) (hrow : row < shared.mesh.count)
    (hcolumn : column < shared.mesh.count) :
    Nonempty (ExactSphericalComparisonTriangle (I := I)
      (pinchingConstant (I := I) hdim cov htor)
      (squareGridVertex fan shared.mesh.count row column)
      (squareGridVertex fan shared.mesh.count (row + 1) column)
      (squareGridVertex fan shared.mesh.count (row + 1) (column + 1))
      (shared.lowerTriangle row column hrow hcolumn)) := by
  have hcurvature : 0 < pinchingConstant (I := I) hdim cov htor := by
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  obtain ⟨hfirst, hthird, hperimeter⟩ :=
    shared.lowerTriangle_comparisonBounds hcurvature row column hrow hcolumn
  exact exists_exactSphericalComparisonTriangle (I := I)
    hdim cov htor hmet hpinch (shared.lowerTriangle row column hrow hcolumn)
      hfirst hthird hperimeter

set_option maxHeartbeats 6000000 in
theorem SharedMinimizingEdgeFanMesh.exists_upperExactComparisonTriangle
    [RegularSpace N] [SigmaCompactSpace N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {fan : ℝ × ℝ → N}
    (shared : SharedMinimizingEdgeFanMesh
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor)) fan)
    (row column : ℕ) (hrow : row < shared.mesh.count)
    (hcolumn : column < shared.mesh.count) :
    Nonempty (ExactSphericalComparisonTriangle (I := I)
      (pinchingConstant (I := I) hdim cov htor)
      (squareGridVertex fan shared.mesh.count row column)
      (squareGridVertex fan shared.mesh.count (row + 1) (column + 1))
      (squareGridVertex fan shared.mesh.count row (column + 1))
      (shared.upperTriangle row column hrow hcolumn)) := by
  have hcurvature : 0 < pinchingConstant (I := I) hdim cov htor := by
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  obtain ⟨hfirst, hthird, hperimeter⟩ :=
    shared.upperTriangle_comparisonBounds hcurvature row column hrow hcolumn
  exact exists_exactSphericalComparisonTriangle (I := I)
    hdim cov htor hmet hpinch (shared.upperTriangle row column hrow hcolumn)
      hfirst hthird hperimeter

set_option maxHeartbeats 6000000 in
theorem SharedCoherentMinimizingGeodesicEdgeFanMesh.exists_lowerExactComparisonTriangle
    [RegularSpace N] [SigmaCompactSpace N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {fan : ℝ × ℝ → N}
    (shared : SharedCoherentMinimizingGeodesicEdgeFanMesh (I := I)
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor)) fan)
    (row column : ℕ) (hrow : row < shared.mesh.count)
    (hcolumn : column < shared.mesh.count)
    (hfirstSecond : squareGridVertex fan shared.mesh.count row column ≠
      squareGridVertex fan shared.mesh.count (row + 1) column)
    (hfirstThird : squareGridVertex fan shared.mesh.count row column ≠
      squareGridVertex fan shared.mesh.count (row + 1) (column + 1)) :
    ∃ comparison : ExactSphericalComparisonTriangle (I := I)
        (pinchingConstant (I := I) hdim cov htor)
        (squareGridVertex fan shared.mesh.count row column)
        (squareGridVertex fan shared.mesh.count (row + 1) column)
        (squareGridVertex fan shared.mesh.count (row + 1) (column + 1))
        (shared.lowerTriangle row column hrow hcolumn).toMetricTriangle,
      comparison.firstDirection =
          (shared.lowerTriangle row column hrow hcolumn).firstSecond.unitForward ∧
        comparison.thirdDirection =
          (shared.lowerTriangle row column hrow hcolumn).thirdFirst.reverse.unitForward := by
  have hcurvature : 0 < pinchingConstant (I := I) hdim cov htor := by
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  obtain ⟨hfirst, hthird, hperimeter⟩ :=
    shared.lowerTriangle_comparisonBounds hcurvature rfl row column hrow hcolumn
  exact exists_exactSphericalComparisonTriangle_of_coherent (I := I)
    hdim cov htor hmet hpinch (shared.lowerTriangle row column hrow hcolumn)
      hfirstSecond hfirstThird hfirst hthird hperimeter

set_option maxHeartbeats 6000000 in
theorem SharedCoherentMinimizingGeodesicEdgeFanMesh.exists_upperExactComparisonTriangle
    [RegularSpace N] [SigmaCompactSpace N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {fan : ℝ × ℝ → N}
    (shared : SharedCoherentMinimizingGeodesicEdgeFanMesh (I := I)
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor)) fan)
    (row column : ℕ) (hrow : row < shared.mesh.count)
    (hcolumn : column < shared.mesh.count)
    (hfirstSecond : squareGridVertex fan shared.mesh.count row column ≠
      squareGridVertex fan shared.mesh.count (row + 1) (column + 1))
    (hfirstThird : squareGridVertex fan shared.mesh.count row column ≠
      squareGridVertex fan shared.mesh.count row (column + 1)) :
    ∃ comparison : ExactSphericalComparisonTriangle (I := I)
        (pinchingConstant (I := I) hdim cov htor)
        (squareGridVertex fan shared.mesh.count row column)
        (squareGridVertex fan shared.mesh.count (row + 1) (column + 1))
        (squareGridVertex fan shared.mesh.count row (column + 1))
        (shared.upperTriangle row column hrow hcolumn).toMetricTriangle,
      comparison.firstDirection =
          (shared.upperTriangle row column hrow hcolumn).firstSecond.unitForward ∧
        comparison.thirdDirection =
          (shared.upperTriangle row column hrow hcolumn).thirdFirst.reverse.unitForward := by
  have hcurvature : 0 < pinchingConstant (I := I) hdim cov htor := by
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  obtain ⟨hfirst, hthird, hperimeter⟩ :=
    shared.upperTriangle_comparisonBounds hcurvature rfl row column hrow hcolumn
  exact exists_exactSphericalComparisonTriangle_of_coherent (I := I)
    hdim cov htor hmet hpinch (shared.upperTriangle row column hrow hcolumn)
      hfirstSecond hfirstThird hfirst hthird hperimeter

set_option maxHeartbeats 4000000 in
theorem exists_sharedExactComparison_exponentialHingeFanMesh
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [ConnectedSpace N] [Nonempty N]
    [I.Boundaryless]
    [Bundle.RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := N)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hpinch : QuarterPinched cov)
    (vertex : N) (first last : TangentSpace I vertex) :
    Nonempty (SharedMinimizingEdgeFanMesh
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      (exponentialHingeFan (I := I) vertex first last)) := by
  have hcurvature : 0 < pinchingConstant (I := I) hdim cov htor := by
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  exact exists_sharedMinimizingEdge_exponentialHingeFanMesh (I := I)
    hdim vertex first last _ (comparisonMeshRadius_pos hcurvature)

end ConvexSubdivision

end Submission.SphereTheorem
