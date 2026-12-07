-- Adapted from this LOT tree, o058/x0145 at 045cb13, CriticalSobolev.lean.
-- Adapted from this LOT tree, o008/x0024 at 4f740b0, CriticalSobolev.lean.
-- The cutoff and covering arguments adapt o053 GraphSobolev and LocalSobolev,
-- originally o008/x0017 at 4866f50, to the critical Sobolev exponent.
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.GraphSobolev

/-! # Critical Sobolev control for the physical Hessian graph -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CriticalSobolev

open Submission.Lib.MonopoleVortices Submission.Lib.ContactMonopole
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.LocalSobolev (lpNorm_pow)
open Set Metric MeasureTheory Filter Function
open scoped ENNReal NNReal Topology ContDiff Manifold
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_ball)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local instance : (volume : Measure BoxSpace).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _

/-- The Euclidean Gagliardo–Nirenberg–Sobolev inequality in the integral form
at the critical exponent in dimension three. The constant is uniform over the supported functions. -/
theorem compact_sixth_power : ∃ C ≥ (0:ℝ), ∀ (f : BoxSpace → W), ContDiff ℝ 1 f →
    tsupport f ⊆ closedBall 0 1 →
    (∫ x, ‖f x‖^6) ≤ C*(∫ x, ‖fderiv ℝ f x‖^2)^3 := by
  let K := eLpNormLESNormFDerivOfLeConst W (volume : Measure BoxSpace) (closedBall 0 1) 2 6
  refine ⟨(K:ℝ)^6,by positivity,?_⟩
  intro f hf hsup
  have hfs : HasCompactSupport f := (isCompact_closedBall (0 : BoxSpace) 1).of_isClosed_subset
    (isClosed_tsupport _) hsup
  have hd := hf.continuous_fderiv (by simp)
  have hm := hd.memLp_of_hasCompactSupport (μ := volume) (p := 2) (hfs.fderiv ℝ)
  have dim : Module.finrank ℝ BoxSpace = 3 := by simp [BoxSpace,Module.finrank_prod,Complex.finrank_real_complex]
  have h := eLpNorm_le_eLpNorm_fderiv_of_le (F := W) volume hf ((subset_tsupport f).trans hsup)
    (p := 2) (q := 6) (by norm_num) (by rw [dim]; norm_num) (by rw [dim]; norm_num)
    isBounded_closedBall
  have real_est : lpNorm f 6 volume ≤ (K:ℝ) * lpNorm (fderiv ℝ f) 2 volume := by
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hm.eLpNorm_ne_top) h
    simpa only [ENNReal.coe_ofNat,ENNReal.toReal_mul,ENNReal.coe_toReal,toReal_eLpNorm,K] using hto
  rw [← lpNorm_pow hf.continuous.aestronglyMeasurable (by decide : 6 ≠ 0),
    ← lpNorm_pow hd.aestronglyMeasurable (by decide : 2 ≠ 0)]
  convert pow_le_pow_left₀ (lpNorm_nonneg (f := f)) real_est 6 using 1
  push_cast
  ring

/-- On a strictly smaller box no boundary condition is needed. The constant
depends only on the two radii and the finite-dimensional target. -/
theorem interior_sixth_power {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ C ≥ (0:ℝ), ∀ (v : BoxSpace → W), ContDiffOn ℝ 1 v wideBox →
      (∫ x in ball 0 ρ, ‖v x‖^6) ≤ C*(∫ x in box, ‖v x‖^2 + ‖fderiv ℝ v x‖^2)^3 := by
  let b : ContDiffBump (0 : BoxSpace) := ⟨ρ,(ρ+1)/2,hρ,by linarith⟩
  have hout : b.rOut < 1 := by dsimp [b]; linarith
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : BoxSpace) 1).exists_bound_of_continuousOn
    (((b.contDiff (n := 1)).continuous_fderiv (by simp)).continuousOn)
  obtain ⟨S,hS,hSob⟩ := compact_sixth_power (W := W)
  let A := 2*(1+D^2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨S*A^3,by positivity,?_⟩
  intro v hv
  let f : BoxSpace → W := fun x => b x • v x
  have hsup : tsupport f ⊆ closedBall 0 b.rOut :=
    (tsupport_smul_subset_left (b : BoxSpace → ℝ) v).trans (by rw [b.tsupport_eq])
  have hbox : closedBall (0:BoxSpace) b.rOut ⊆ box := box_ball ▸ closedBall_subset_ball hout
  have hwide : closedBall (0:BoxSpace) 1 ⊆ wideBox := closedBall_subset_ball (by norm_num)
  have hf : ContDiff ℝ 1 f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ wideBox
    · exact b.contDiffAt.smul ((hv x hx).contDiffAt (isOpen_ball.mem_nhds hx))
    · have hn : x ∉ tsupport f := fun h => hx (hwide (closedBall_subset_closedBall hout.le (hsup h)))
      exact (contDiffAt_const (c := (0:W))).congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)
  have hi : Integrable (fun x => ‖f x‖^6) := (hf.continuous.norm.pow 6).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:BoxSpace) 1) (by
      intro x hx
      apply closedBall_subset_closedBall hout.le (hsup (subset_tsupport f ?_))
      simpa [mem_support] using hx))
  have lhs : (∫ x in ball 0 ρ, ‖v x‖^6) ≤ ∫ x, ‖f x‖^6 := by
    have he : (∫ x in ball 0 ρ, ‖v x‖^6) = ∫ x in ball 0 ρ, ‖f x‖^6 :=
      setIntegral_congr_fun isOpen_ball.measurableSet fun x hx => by
        simp only [f,b.one_of_mem_closedBall (ball_subset_closedBall hx : x ∈ closedBall 0 ρ),one_smul]
    rw [he]
    exact integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => by positivity) hi
  let W₁ := fun x => ‖v x‖^2 + ‖fderiv ℝ v x‖^2
  have hw : ContinuousOn W₁ wideBox := (hv.continuousOn.norm.pow 2).add
    ((hv.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).norm.pow 2)
  have hiw : IntegrableOn W₁ box := ((hw.mono hwide).integrableOn_compact (isCompact_closedBall _ _)).mono_set
    (box_ball ▸ ball_subset_closedBall)
  have hip : IntegrableOn (fun x => ‖fderiv ℝ f x‖^2) box :=
    (((hf.continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0:BoxSpace) 1)).mono_set
      (box_ball ▸ ball_subset_closedBall)
  have energy : (∫ x, ‖fderiv ℝ f x‖^2) ≤ A*∫ x in box, W₁ x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := box) (fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ (fun hh => hx (hbox (hsup hh)))]; simp), ← integral_const_mul]
    apply integral_mono_ae hip (hiw.const_mul A)
    apply ae_restrict_of_forall_mem (box_ball ▸ isOpen_ball.measurableSet)
    intro x hx
    have hx' : x ∈ closedBall (0:BoxSpace) 1 := ball_subset_closedBall (box_ball ▸ hx)
    have dv := ((hv x (hwide hx')).contDiffAt (isOpen_ball.mem_nhds (hwide hx'))).differentiableAt (by simp)
    have hd₁ : ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ v x‖ + D*‖v x‖ := by
      rw [show fderiv ℝ f x = _ from fderiv_fun_smul ((b.contDiff (n := 1)).differentiable (by simp) x) dv]
      apply (norm_add_le ..).trans
      rw [norm_smul,Real.norm_of_nonneg b.nonneg,ContinuousLinearMap.norm_smulRight_apply]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) b.le_one)
        (mul_le_mul_of_nonneg_right (hD x hx') (norm_nonneg _))
    have hD₀ := (norm_nonneg _).trans (hD x hx')
    have h₂ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hd₁
    dsimp only [A,W₁]
    nlinarith [sq_nonneg (‖fderiv ℝ v x‖ - D*‖v x‖),sq_nonneg (D*‖fderiv ℝ v x‖)]
  calc
    _ ≤ _ := lhs
    _ ≤ _ := hSob f hf (hsup.trans (closedBall_subset_closedBall hout.le))
    _ ≤ S*(A*(∫ x in box, W₁ x))^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) energy _) hS
    _ = _ := by dsimp [W₁]; ring

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__smallCurvaturePrimitive (pullOne box_in_double box_open box_ball)
open MeasureTheory Set Metric UniformSpace SpectralBands HessianGradient ChartGaugeGradient BandSampling
open scoped Manifold ContDiff Topology ENNReal NNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The Sobolev estimate for any smooth variation in the unperturbed frame.
No spectral window, connection or solution enters its constant. -/
theorem frame_sixth_power : ∃ C ≥ (0 : ℝ), ∀ v : M → Variation, ContMDiff I 𝓘(ℝ,Variation) ∞ v →
    (∫ x, ‖v x‖^6 ∂g.vol) ≤ C*(∫ x, mass v x + kinetic g.frame 0 v x ∂g.vol)^3 := by
  obtain ⟨ρ,hρ,J,hJ,small⟩ := Submission.Obl.Weinstein__irreducibleSliceProjectionChart.LocalSobolev.shrunk_integral g
  obtain ⟨S,hS,localBound⟩ := interior_sixth_power (W := Variation) hρ.1 hρ.2
  obtain ⟨B,hB,covect⟩ := cover_covectors c g.frame
  obtain ⟨T,hT,compare⟩ := CoverIntegration.cover_integral_comparison g
  let K := 1+18*B^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  refine ⟨J*c.size*S*(K*T)^3,by positivity,?_⟩
  intro v hv
  let Z := fun x => mass v x+kinetic g.frame 0 v x
  have hz : Continuous Z := (mass_continuous hv.continuous).add (kinetic_continuous g.frame 0 hv)
  have hz₀ (x) : 0 ≤ Z x := add_nonneg (fiberPair_nonneg _) (kinetic_nonneg ..)
  have htot := (compare Z hz hz₀).2
  have hchart (i : Fin c.size) : (∫ p in ball 0 ρ, ‖v (c.chart i p)‖^6) ≤ S*((K*T)*∫ x, Z x ∂g.vol)^3 := by
    let V := v ∘ c.chart i
    have hV : ContDiffOn ℝ 1 V wideBox := fun p hp =>
      (((hv _).comp p (c.smooth i p (ball_subset_closedBall hp)).2.1).contDiffAt.of_le (by simp)).contDiffWithinAt
    apply (localBound V hV).trans
    apply mul_le_mul_of_nonneg_left _ hS
    apply pow_le_pow_left₀ (integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    have comp := CoverIntegration.chart_integrable i hz
    have hwide : closedBall (0:BoxSpace) 1 ⊆ wideBox := closedBall_subset_ball (by norm_num)
    have hi : IntegrableOn (fun p => ‖V p‖^2+‖fderiv ℝ V p‖^2) box :=
      ((((hV.continuousOn.norm.pow 2).add ((hV.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).norm.pow 2)).mono hwide).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        (box_ball ▸ ball_subset_closedBall)
    have bound : (∫ p in box, ‖V p‖^2+‖fderiv ℝ V p‖^2) ≤ K*∫ p in box, Z (c.chart i p) := by
      rw [← integral_const_mul]
      apply integral_mono_ae hi (comp.const_mul K)
      apply ae_restrict_of_forall_mem box_open.measurableSet
      intro p hp
      have zeroPot : ‖pullOne I (c.chart i) (0:OneForm I (M := M)) p - fderiv ℝ (fun _ : BoxSpace => (0:ℝ)) p‖ ≤ 0 := by
        change ‖(0 : TangentSpace I (c.chart i p) →L[ℝ] ℝ).comp _ - _‖ ≤ 0
        simp
        apply ContinuousLinearMap.ext
        intro w
        rfl
      have der := coordinate_deriv_bound g.frame 0 (c.smooth i p (box_in_double hp)).2.1 hv
        (differentiableAt_const (c := (0:ℝ))) (zero_le_one.trans hB)
        (fun j => covect i j p (box_in_double hp)) le_rfl zeroPot
      have hg : gauged (fun _ => 0) (v ∘ c.chart i) = V := by
        funext y
        simp [gauged,rotor,turn_apply,V]
      rw [hg] at der
      simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero] at der
      change ‖fderiv ℝ V p‖^2 ≤ 18*B^2*kinetic g.frame 0 v (c.chart i p) at der
      have massbd := norm_sq_le_metric (V p)
      change ‖V p‖^2 ≤ mass v (c.chart i p) at massbd
      dsimp only [K,Z]
      nlinarith only [massbd,der,kinetic_nonneg g.frame 0 v (c.chart i p),
        mul_nonneg (sq_nonneg B) (fiberPair_nonneg (v (c.chart i p)))]
    apply bound.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK
    exact (Finset.single_le_sum (fun j _ => integral_nonneg (fun p => hz₀ (c.chart j p))) (Finset.mem_univ i)).trans htot
  have start := small _ (hv.continuous.norm.pow 6) (fun x => pow_nonneg (norm_nonneg (v x)) 6)
  apply start.trans
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hchart i
  calc
    _ ≤ J*∑ _i : Fin c.size, (S*((K*T)*∫ x, Z x ∂g.vol)^3) := mul_le_mul_of_nonneg_left hsum hJ
    _ = _ := by simp [Z]; ring

variable [T2Space M] [I.Boundaryless] {u : Configuration I M}
  (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

theorem graph_sixth_power : ∃ C ≥ (0:ℝ), ∀ v : Domain g,
    (∫ x, ‖field g v x‖^6 ∂g.vol) ≤ C*(‖v‖^2+‖operator g hu r t v‖^2)^3 := by
  let : IsFiniteMeasure g.vol := framed_volume_finite g
  obtain ⟨S,hS,sob⟩ := frame_sixth_power g
  obtain ⟨B,hB,kin⟩ := graph_energy_bound g hu r t
  refine ⟨S*(1+B)^3,by positivity,?_⟩
  intro v
  let F := field g v
  have hF := field_smooth g v
  have hm := (mass_continuous hF.continuous).integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
  have hk := (kinetic_continuous g.frame 0 hF).integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
  have he := sob F hF
  rw [integral_add hm hk,show (∫ x, mass F x ∂g.vol) = ‖v‖^2 from (norm_sq_eq g v).symm] at he
  apply he.trans
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hS
  apply pow_le_pow_left₀ (add_nonneg (sq_nonneg _) (integral_nonneg fun x => kinetic_nonneg ..))
  have e := kin v
  nlinarith only [e,sq_nonneg ‖operator g hu r t v‖]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CriticalSobolev
