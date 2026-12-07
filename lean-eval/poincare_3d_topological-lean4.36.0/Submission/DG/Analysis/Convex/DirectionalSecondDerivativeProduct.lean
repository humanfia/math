-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Integral/OneSidedFatou.lean, DifferentialGeometry/Analysis/Convex/IntegrableDirectionalDistribution.lean, DifferentialGeometry/Analysis/Convex/SecondDerivative.lean, DifferentialGeometry/Analysis/Convex/DirectionalSecondDerivative.lean, DifferentialGeometry/Analysis/Integration/Integral/LocalIntegrabilityTests.lean, DifferentialGeometry/Analysis/Convex/DirectionalLocalIntegrability.lean, DifferentialGeometry/Analysis/Convex/DirectionalSecondDerivativeProduct.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Submission.DG.Analysis.Convex.Distribution
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/OneSidedFatou.lean ======
section


open Filter MeasureTheory
open scoped Topology

namespace MeasureTheory

theorem integrable_of_tendsto_integral_of_eventually_le
    {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {F : ℕ → A → ℝ} {f B : A → ℝ} {L : ℝ}
    (hF : ∀ n, Integrable (F n) μ) (hB : Integrable B μ)
    (hF_le : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, F n x ≤ B x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hint : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 L)) :
    Integrable f μ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hF_le
  let G : ℕ → A → ℝ := fun n x => B x - F (n + N) x
  have hG : ∀ n, Integrable (G n) μ := fun n => hB.sub (hF (n + N))
  have hG_nonneg : ∀ n, ∀ᵐ x ∂μ, 0 ≤ G n x := fun n =>
    (hN (n + N) (Nat.le_add_left N n)).mono fun x hx => sub_nonneg.mpr hx
  have hGlim : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (B x - f x)) := by
    filter_upwards [hlim] with x hx
    exact tendsto_const_nhds.sub (hx.comp (tendsto_add_atTop_nat N))
  have hGintegral : ∀ n, (∫⁻ x, ‖G n x‖ₑ ∂μ) =
      ENNReal.ofReal ((∫ x, B x ∂μ) - ∫ x, F (n + N) x ∂μ) := by
    intro n
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hG n)]
    congr 1
    calc
      (∫ x, ‖G n x‖ ∂μ) = ∫ x, G n x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hG_nonneg n] with x hx
        exact Real.norm_of_nonneg hx
      _ = _ := integral_sub hB (hF (n + N))
  have hGintlim : Tendsto (fun n => ∫⁻ x, ‖G n x‖ₑ ∂μ) atTop
      (𝓝 (ENNReal.ofReal ((∫ x, B x ∂μ) - L))) := by
    simp_rw [hGintegral]
    exact ENNReal.tendsto_ofReal
      (tendsto_const_nhds.sub (hint.comp (tendsto_add_atTop_nat N)))
  have hGfin : Integrable (fun x => B x - f x) μ := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hG n).aestronglyMeasurable) hGlim, ?_⟩
    calc
      (∫⁻ x, ‖B x - f x‖ₑ ∂μ) = ∫⁻ x, liminf (fun n => ‖G n x‖ₑ) atTop ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hGlim] with x hx
        exact hx.enorm.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ‖G n x‖ₑ ∂μ) atTop :=
        lintegral_liminf_le' (fun n => (hG n).aestronglyMeasurable.aemeasurable.enorm)
      _ < ⊤ := by rw [hGintlim.liminf_eq]; exact ENNReal.ofReal_lt_top
  have hfinal : Integrable (fun x => B x - (B x - f x)) μ := hB.sub hGfin
  simpa only [sub_sub_cancel] using hfinal

end MeasureTheory
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/OneSidedFatou.lean ======

-- ====== begin DifferentialGeometry/Analysis/Convex/IntegrableDirectionalDistribution.lean ======
section



noncomputable section

open Filter MeasureTheory Set
open scoped Convolution Pointwise Topology

namespace DifferentialGeometry.Analysis

theorem integrable_mul_and_integral_mul_fderiv_fderiv_le_of_concaveOn_sub_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
    [MeasurableSpace E] [BorelSpace E] {mu : Measure E}
    [SFinite mu] [mu.IsAddLeftInvariant] [mu.IsNegInvariant] [IsFiniteMeasureOnCompacts mu]
    {f phi q : E → Real} {U : Set E} (B : E →L[Real] E →L[Real] Real)
    (hf : ConcaveOn Real U (fun x ↦ f x - B x x / 2)) (hU : IsOpen U)
    (hphi : ContDiff Real 2 phi) (hsupp : HasCompactSupport phi)
    (hsuppU : tsupport phi ⊆ U) (hphi_nonneg : ∀ x, 0 ≤ phi x) (v : E)
    (h : Nat → Real) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0)
    (hlim : ∀ᵐ x ∂mu, x ∈ U → Tendsto
      (fun n ↦ (f (x + h n • v) - 2 * f x + f (x - h n • v)) / (h n) ^ 2)
      atTop (𝓝 (q x))) :
    Integrable (fun x ↦ q x * phi x) mu ∧
      (∫ x, f x * fderiv Real (fun y ↦ fderiv Real phi y v) x v ∂mu) ≤
        ∫ x, q x * phi x ∂mu := by
  classical
  obtain ⟨V, hV, hVU⟩ := compact_open_separated_add_right hsupp.isCompact hU hsuppU
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.mem_nhds_iff.mp hV
  let delta : Real := epsilon / 2
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  let K : Set E := tsupport phi + Metric.closedBall 0 delta
  have hK : IsCompact K := hsupp.isCompact.add (isCompact_closedBall 0 delta)
  have hKU : K ⊆ U := by
    intro z hz
    rcases hz with ⟨x, hx, w, hw, rfl⟩
    apply hVU
    refine ⟨x, hx, w, hball ?_, rfl⟩
    apply Metric.mem_ball.mpr
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by dsimp only [delta]; linarith)
  have hsuppK : tsupport phi ⊆ K := by
    intro x hx
    exact ⟨x, hx, 0, Metric.mem_closedBall_self hdelta.le, add_zero x⟩
  have hshift : ∀ x ∈ tsupport phi, ∀ w : E, ‖w‖ ≤ delta →
      x + w ∈ K ∧ x - w ∈ K := by
    intro x hx w hw
    constructor
    · exact ⟨x, hx, w, by simpa only [Metric.mem_closedBall, dist_zero_right] using hw, rfl⟩
    · exact ⟨x, hx, -w, by simpa only [Metric.mem_closedBall, dist_zero_right,
        norm_neg] using hw, (sub_eq_add_neg x w).symm⟩
  have hpoly : Continuous (fun x : E ↦ B x x / 2) := by fun_prop
  have hfcont : ContinuousOn f U := by
    have hsum : ContinuousOn (fun x ↦ (f x - B x x / 2) + B x x / 2) U :=
      (ConcaveOn.continuousOn hU hf).add hpoly.continuousOn
    simpa only [sub_add_cancel] using hsum
  let F : E → Real := K.indicator f
  have hFint : Integrable F mu :=
    (ContinuousOn.integrableOn_compact hK (hfcont.mono hKU)).integrable_indicator
      hK.measurableSet
  have hsmall : ∀ᶠ n in atTop, ‖h n • v‖ ≤ delta := by
    have hvec : Tendsto (fun n ↦ h n • v) atTop (𝓝 (0 : E)) := by
      simpa only [zero_smul] using hh.smul_const v
    have hevent := hvec (Metric.ball_mem_nhds (0 : E) hdelta)
    filter_upwards [hevent] with n hn
    have hnorm : ‖h n • v‖ < delta := by
      simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hn
    exact hnorm.le
  let D : Nat → E → Real := fun n x ↦
    (F (x + h n • v) - 2 * F x + F (x - h n • v)) / (h n) ^ 2 * phi x
  have hDint : ∀ n, Integrable (D n) mu := by
    intro n
    have hraw : Integrable (fun x ↦
        (F (x + h n • v) - 2 * F x + F (x - h n • v)) / (h n) ^ 2) mu :=
      (((hFint.comp_add_right (h n • v)).sub (hFint.const_mul 2)).add
        (hFint.comp_sub_right (h n • v))).div_const _
    simpa only [D, smul_eq_mul] using
      hraw.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hphi.continuous hsupp
  have hDevent : ∀ᶠ n in atTop, ∀ᵐ x ∂mu, D n x ≤ B v v * phi x := by
    filter_upwards [hsmall] with n hn
    apply Eventually.of_forall
    intro x
    by_cases hx : phi x = 0
    · simp only [D, hx, mul_zero, le_refl]
    have hxK : x ∈ tsupport phi := subset_tsupport phi hx
    have hplus := (hshift x hxK (h n • v) hn).1
    have hminus := (hshift x hxK (h n • v) hn).2
    have hconc := hf.2 (hKU hplus) (hKU hminus)
      (show (0 : Real) ≤ 1 / 2 by norm_num)
      (show (0 : Real) ≤ 1 / 2 by norm_num) (by norm_num)
    have hmid : (1 / 2 : Real) • (x + h n • v) + (1 / 2 : Real) • (x - h n • v) = x := by
      module
    rw [hmid] at hconc
    simp only [smul_eq_mul, map_add, map_sub, map_smul,
      add_apply, sub_apply, smul_apply] at hconc
    have hnum : f (x + h n • v) - 2 * f x + f (x - h n • v) ≤
        B v v * (h n) ^ 2 := by nlinarith [hconc]
    dsimp only [D, F]
    rw [indicator_of_mem hplus, indicator_of_mem (hsuppK hxK), indicator_of_mem hminus]
    exact mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (sq_pos_of_ne_zero (hne n))).mpr hnum) (hphi_nonneg x)
  have hDlim : ∀ᵐ x ∂mu,
      Tendsto (fun n ↦ D n x) atTop (𝓝 (q x * phi x)) := by
    filter_upwards [hlim] with x hx
    by_cases hxzero : phi x = 0
    · simpa only [D, hxzero, mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : Nat ↦ (0 : Real)) atTop (𝓝 0))
    have hxK : x ∈ tsupport phi := subset_tsupport phi hxzero
    apply ((hx (hsuppU hxK)).mul_const (phi x)).congr'
    filter_upwards [hsmall] with n hn
    have hplus := (hshift x hxK (h n • v) hn).1
    have hminus := (hshift x hxK (h n • v) hn).2
    simp only [D, F, indicator_of_mem hplus,
      indicator_of_mem (hsuppK hxK), indicator_of_mem hminus]
  have hpair := hFint.tendsto_integral_mul_directional_second_difference
    hphi hsupp v h hh hne
  have hBint : Integrable (fun x ↦ B v v * phi x) mu :=
    (hphi.continuous.integrable_of_hasCompactSupport hsupp).const_mul (B v v)
  have hq := MeasureTheory.integrable_of_tendsto_integral_of_eventually_le
    hDint hBint hDevent hDlim hpair
  have hbound := MeasureTheory.tendsto_integral_le_integral_of_eventually_le
    hDint hq hBint hDevent hDlim hpair
  have heq : (∫ x, F x * fderiv Real (fun y ↦ fderiv Real phi y v) x v ∂mu) =
      ∫ x, f x * fderiv Real (fun y ↦ fderiv Real phi y v) x v ∂mu := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ tsupport phi
    · simp only [F, indicator_of_mem (hsuppK hx)]
    · have hx' : x ∉ tsupport (fun y ↦ fderiv Real phi y v) :=
        fun hmem ↦ hx (tsupport_fderiv_apply_subset Real v hmem)
      simp only [fderiv_of_notMem_tsupport Real hx', zero_apply, mul_zero]
  exact ⟨hq, by rwa [heq] at hbound⟩

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Convex/IntegrableDirectionalDistribution.lean ======

-- ====== begin DifferentialGeometry/Analysis/Convex/SecondDerivative.lean ======
section


open Set Filter Asymptotics
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus

private theorem norm_sub_le_of_norm_deriv_right_le_uIcc
    {f g : ℝ → ℝ} {x y C : ℝ}
    (hf : ContinuousOn f (uIcc x y))
    (hderiv : ∀ z ∈ uIcc x y, HasDerivWithinAt f (g z) (Ici z) z)
    (hbound : ∀ z ∈ uIcc x y, ‖g z‖ ≤ C) :
    ‖f y - f x‖ ≤ C * |y - x| := by
  rcases le_total x y with hxy | hyx
  · rw [uIcc_of_le hxy] at hf hderiv hbound
    simpa only [abs_of_nonneg (sub_nonneg.mpr hxy)] using
      norm_image_sub_le_of_norm_deriv_right_le_segment hf
        (fun z hz => hderiv z ⟨hz.1, hz.2.le⟩)
        (fun z hz => hbound z ⟨hz.1, hz.2.le⟩) y ⟨hxy, le_rfl⟩
  · rw [uIcc_of_ge hyx] at hf hderiv hbound
    have h := norm_image_sub_le_of_norm_deriv_right_le_segment hf
      (fun z hz => hderiv z ⟨hz.1, hz.2.le⟩)
      (fun z hz => hbound z ⟨hz.1, hz.2.le⟩) x ⟨hyx, le_rfl⟩
    rw [norm_sub_rev] at h
    simpa only [abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub] using h

theorem isLittleO_sub_sq_of_hasDeriv_right
    {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hf : ContinuousOn f U)
    (hderiv : ∀ y ∈ U, HasDerivWithinAt f (g y) (Ici y) y)
    {x : ℝ} (hx : x ∈ U) (hg : g =o[𝓝 x] fun y => y - x) :
    (fun y => f y - f x) =o[𝓝 x] fun y => (y - x) ^ 2 := by
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds hx) (hg.bound hε))
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  have hsegment : ∀ z ∈ uIcc x y, z ∈ U ∧ ‖g z‖ ≤ ε * ‖z - x‖ := by
    intro z hz
    apply hball
    have hzdist := Real.dist_left_le_of_mem_uIcc hz
    rw [dist_comm x z, dist_comm x y] at hzdist
    exact hzdist.trans_lt hy
  have hbound : ∀ z ∈ uIcc x y, ‖g z‖ ≤ ε * |y - x| := by
    intro z hz
    refine (hsegment z hz).2.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    simpa only [Real.norm_eq_abs] using abs_sub_left_of_mem_uIcc hz
  have h := norm_sub_le_of_norm_deriv_right_le_uIcc
    (hf.mono (fun z hz => (hsegment z hz).1))
    (fun z hz => hderiv z (hsegment z hz).1) hbound
  simpa only [Real.norm_eq_abs, abs_pow, pow_two, abs_mul, mul_assoc] using h

theorem isLittleO_sub_quadratic_of_hasDeriv_right
    {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hf : ContinuousOn f U)
    (hderiv : ∀ y ∈ U, HasDerivWithinAt f (g y) (Ici y) y)
    {x q : ℝ} (hx : x ∈ U) (hg : HasDerivAt g q x) :
    (fun y => f y - f x - g x * (y - x) - q / 2 * (y - x) ^ 2)
      =o[𝓝 x] fun y => (y - x) ^ 2 := by
  let R : ℝ → ℝ := fun y => f y - f x - g x * (y - x) - q / 2 * (y - x) ^ 2
  have hRc : ContinuousOn R U := by
    dsimp [R]
    exact ((hf.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).sub
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
  have hRd : ∀ y ∈ U,
      HasDerivWithinAt R (g y - g x - (y - x) * q) (Ici y) y := by
    intro y hy
    dsimp only [R]
    convert! (((hderiv y hy).sub_const (f x)).sub
      (((hasDerivAt_id y).sub_const x).const_mul (g x)).hasDerivWithinAt).sub
        ((((hasDerivAt_id y).sub_const x).pow 2).const_mul (q / 2)).hasDerivWithinAt using 1
    simp only [id_eq]
    ring
  have hgo : (fun y => g y - g x - (y - x) * q) =o[𝓝 x] fun y => y - x := by
    simpa only [smul_eq_mul] using hg.isLittleO
  have h := isLittleO_sub_sq_of_hasDeriv_right hU hRc hRd hx hgo
  simpa only [R, sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] using h


theorem tendsto_second_central_difference_of_hasDeriv_right
    {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hf : ContinuousOn f U)
    (hderiv : ∀ y ∈ U, HasDerivWithinAt f (g y) (Ici y) y)
    {x q : ℝ} (hx : x ∈ U) (hg : HasDerivAt g q x) :
    Tendsto (fun h => (f (x + h) - 2 * f x + f (x - h)) / h ^ 2)
      (𝓝[≠] 0) (𝓝 q) := by
  let R : ℝ → ℝ := fun y => f y - f x - g x * (y - x) - q / 2 * (y - x) ^ 2
  have hR : R =o[𝓝 x] fun y => (y - x) ^ 2 :=
    isLittleO_sub_quadratic_of_hasDeriv_right hU hf hderiv hx hg
  have hp0 : Tendsto (fun h : ℝ => x + h) (𝓝 0) (𝓝 x) := by
    simpa only [add_zero, id_eq] using! tendsto_const_nhds.add
      (tendsto_id : Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0))
  have hm0 : Tendsto (fun h : ℝ => x - h) (𝓝 0) (𝓝 x) := by
    simpa only [sub_zero, id_eq] using! tendsto_const_nhds.sub
      (tendsto_id : Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0))
  have hp : Tendsto (fun h => R (x + h) / h ^ 2) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, add_sub_cancel_left] using
      hR.tendsto_div_nhds_zero.comp hp0
  have hm : Tendsto (fun h => R (x - h) / h ^ 2) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, sub_sub_cancel_left, neg_sq] using
      hR.tendsto_div_nhds_zero.comp hm0
  have hlim : Tendsto (fun h => R (x + h) / h ^ 2 + R (x - h) / h ^ 2 + q)
      (𝓝[≠] 0) (𝓝 q) := by
    simpa only [zero_add] using ((hp.add hm).add_const q).mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hne : h ≠ 0 := hh
  dsimp only [R]
  field_simp
  ring

end DifferentialGeometry.Analysis.Calculus

namespace ConvexOn

variable {U : Set ℝ} {f : ℝ → ℝ}

theorem ae_tendsto_second_central_difference (hf : ConvexOn ℝ U f) (hU : IsOpen U) :
    ∀ᵐ x, x ∈ U →
      Tendsto (fun h => (f (x + h) - 2 * f x + f (x - h)) / h ^ 2)
        (𝓝[≠] 0) (𝓝 (deriv (fun y => derivWithin f (Ioi y) y) x)) := by
  have hmono : MonotoneOn (fun y => derivWithin f (Ioi y) y) U := by
    simpa only [hU.interior_eq] using hf.monotoneOn_rightDeriv
  filter_upwards [hmono.ae_differentiableWithinAt_of_mem] with x hdx
  intro hx
  apply DifferentialGeometry.Analysis.Calculus.tendsto_second_central_difference_of_hasDeriv_right
    hU (hf.continuousOn hU) (fun y hy =>
      (hf.hasDerivWithinAt_rightDeriv_of_mem_interior (by rwa [hU.interior_eq])).Ici_of_Ioi)
    hx
  exact ((hdx hx).differentiableAt (hU.mem_nhds hx)).hasDerivAt

end ConvexOn

namespace ConcaveOn

variable {U : Set ℝ} {f : ℝ → ℝ}

theorem ae_tendsto_second_central_difference (hf : ConcaveOn ℝ U f) (hU : IsOpen U) :
    ∀ᵐ x, x ∈ U →
      Tendsto (fun h => (f (x + h) - 2 * f x + f (x - h)) / h ^ 2)
        (𝓝[≠] 0) (𝓝 (deriv (fun y => derivWithin f (Ioi y) y) x)) := by
  filter_upwards [hf.neg.ae_tendsto_second_central_difference hU] with x hx
  intro hxU
  have hlim := (hx hxU).neg
  simp only [derivWithin.neg, deriv.fun_neg, neg_neg] at hlim
  apply hlim.congr'
  filter_upwards with h
  simp only [Pi.neg_apply]
  ring

end ConcaveOn

theorem MonotoneOn.locallyIntegrableOn_deriv {g : ℝ → ℝ} {U : Set ℝ}
    (hg : MonotoneOn g U) (hU : IsOpen U) :
    MeasureTheory.LocallyIntegrableOn (deriv g) U := by
  intro x hx
  obtain ⟨a, b, hxI, hI, hIU⟩ := exists_Icc_mem_subset_of_mem_nhds (hU.mem_nhds hx)
  have hab : a ≤ b := hxI.1.trans hxI.2
  have hm : MonotoneOn g (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hg.mono hIU
  exact ⟨Icc a b, nhdsWithin_le_nhds hI,
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hm.intervalIntegrable_deriv⟩

theorem ConvexOn.locallyIntegrableOn_deriv_rightDeriv {f : ℝ → ℝ} {U : Set ℝ}
    (hf : ConvexOn ℝ U f) (hU : IsOpen U) :
    MeasureTheory.LocallyIntegrableOn (deriv (fun y => derivWithin f (Ioi y) y)) U := by
  have hmono : MonotoneOn (fun y => derivWithin f (Ioi y) y) U := by
    simpa only [hU.interior_eq] using hf.monotoneOn_rightDeriv
  exact hmono.locallyIntegrableOn_deriv hU

theorem ConcaveOn.locallyIntegrableOn_deriv_rightDeriv {f : ℝ → ℝ} {U : Set ℝ}
    (hf : ConcaveOn ℝ U f) (hU : IsOpen U) :
    MeasureTheory.LocallyIntegrableOn (deriv (fun y => derivWithin f (Ioi y) y)) U := by
  have h := (hf.neg.locallyIntegrableOn_deriv_rightDeriv hU).neg
  change MeasureTheory.LocallyIntegrableOn
    (fun x => -deriv (fun y => derivWithin (-f) (Ioi y) y) x) U at h
  simpa only [derivWithin.neg, deriv.fun_neg, neg_neg] using h

namespace DifferentialGeometry.Analysis.Calculus

theorem ae_tendsto_second_central_difference_of_concave_sub_quadratic
    {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ} {C : ℝ}
    (hf : ConcaveOn ℝ U (fun x => f x - C * x ^ 2 / 2)) :
    ∀ᵐ x, x ∈ U →
      Tendsto (fun h => (f (x + h) - 2 * f x + f (x - h)) / h ^ 2)
        (𝓝[≠] 0)
        (𝓝 (deriv (fun y => derivWithin (fun z => f z - C * z ^ 2 / 2) (Ioi y) y) x + C)) := by
  filter_upwards [hf.ae_tendsto_second_central_difference hU] with x hx
  intro hxU
  apply ((hx hxU).add_const C).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hne : h ≠ 0 := hh
  field_simp
  ring

theorem locallyIntegrableOn_second_derivative_of_concave_sub_quadratic
    {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ} {C : ℝ}
    (hf : ConcaveOn ℝ U (fun x => f x - C * x ^ 2 / 2)) :
    MeasureTheory.LocallyIntegrableOn
      (fun x => deriv (fun y => derivWithin (fun z => f z - C * z ^ 2 / 2) (Ioi y) y) x + C) U := by
  exact (hf.locallyIntegrableOn_deriv_rightDeriv hU).add
    (MeasureTheory.locallyIntegrableOn_const C)

end DifferentialGeometry.Analysis.Calculus
end
-- ====== end DifferentialGeometry/Analysis/Convex/SecondDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Convex/DirectionalSecondDerivative.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus

theorem exists_measurable_directional_second_derivative_of_concave_sub_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {f : E → ℝ} {U : Set E} (hU : IsOpen U) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ConcaveOn ℝ U (fun x => f x - B x x / 2))
    (v : E) (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    ∃ q : E → ℝ, Measurable q ∧
      (∀ x, q x = limUnder atTop (fun n =>
        (U.indicator f (x + h n • v) - 2 * U.indicator f x +
          U.indicator f (x - h n • v)) / (h n) ^ 2)) ∧
      ∀ᵐ x ∂μ, x ∈ U →
        Tendsto (fun n => (f (x + h n • v) - 2 * f x + f (x - h n • v)) / (h n) ^ 2)
          atTop (𝓝 (q x)) := by
  classical
  let F : E → ℝ := U.indicator f
  let D : ℕ → E → ℝ := fun n x =>
    (F (x + h n • v) - 2 * F x + F (x - h n • v)) / (h n) ^ 2
  have hfcont : ContinuousOn f U := by
    have hpoly : Continuous (fun x : E => B x x / 2) := by fun_prop
    have hsum : ContinuousOn (fun x => (f x - B x x / 2) + B x x / 2) U :=
      (hf.continuousOn hU).add hpoly.continuousOn
    simpa only [sub_add_cancel] using hsum
  have hFmeas : Measurable F :=
    hfcont.measurable_piecewise continuousOn_const hU.measurableSet
  have hDmeas : ∀ n, Measurable (D n) := by
    intro n
    exact (((hFmeas.comp (continuous_id.add continuous_const).measurable).sub
      (measurable_const.mul hFmeas)).add
        (hFmeas.comp (continuous_id.sub continuous_const).measurable)).div_const _
  let good : Set E := Uᶜ ∪ {x | ∃ c, Tendsto (fun n => D n x) atTop (𝓝 c)}
  have hgood : MeasurableSet good :=
    hU.measurableSet.compl.union (MeasureTheory.measurableSet_exists_tendsto hDmeas)
  have hhne : Tendsto h atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh, Eventually.of_forall hne⟩
  have hgoodAE : ∀ᵐ x ∂μ, x ∈ good := by
    apply MeasureTheory.ae_mem_of_ae_add_linearMap_mem
      (LinearMap.toSpanSingleton ℝ E v) volume μ hgood
    intro a
    let line : ℝ →ᵃ[ℝ] E := AffineMap.lineMap a (a + v)
    have hline : ∀ t, line t = a + t • v := by
      intro t
      simp only [line, AffineMap.lineMap_apply_module', add_sub_cancel_left]
      exact add_comm _ _
    have hlinecont : Continuous line := by
      have heq : (line : ℝ → E) = fun t => a + t • v := funext hline
      rw [heq]
      fun_prop
    let g : ℝ → ℝ := fun t => f (line t) - B (line t) (line t) / 2
    have hg : ConcaveOn ℝ (line ⁻¹' U) g := hf.comp_affineMap line
    have hlineU : IsOpen (line ⁻¹' U) := hU.preimage hlinecont
    filter_upwards [hg.ae_tendsto_second_central_difference hlineU] with t ht
    change a + t • v ∈ good
    by_cases htU : a + t • v ∈ U
    · apply Or.inr
      have htline : t ∈ line ⁻¹' U := by simpa only [mem_preimage, hline] using htU
      have hlim := ((ht htline).comp hhne).add_const (B v v)
      refine ⟨_, hlim.congr' ?_⟩
      have hpU : ∀ᶠ n in atTop, a + t • v + h n • v ∈ U := by
        have hp : Tendsto (fun n => a + t • v + h n • v) atTop (𝓝 (a + t • v)) := by
          simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hh.smul_const v)
        exact hp.eventually (hU.mem_nhds htU)
      have hmU : ∀ᶠ n in atTop, a + t • v - h n • v ∈ U := by
        have hm : Tendsto (fun n => a + t • v - h n • v) atTop (𝓝 (a + t • v)) := by
          simpa only [zero_smul, sub_zero] using tendsto_const_nhds.sub (hh.smul_const v)
        exact hm.eventually (hU.mem_nhds htU)
      filter_upwards [hpU, hmU] with n hnP hnM
      have hp : a + (t + h n) • v = a + t • v + h n • v := by module
      have hm : a + (t - h n) • v = a + t • v - h n • v := by module
      dsimp only [D, F, g, Function.comp_def]
      simp only [hline, hp, hm, indicator_of_mem hnP, indicator_of_mem hnM,
        indicator_of_mem htU, map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply,
        smul_eq_mul]
      field_simp [hne n]
      ring
    · exact Or.inl htU
  let q : E → ℝ := fun x => limUnder atTop (fun n => D n x)
  have hqmeas : Measurable q :=
    (StronglyMeasurable.limUnder (fun n => (hDmeas n).stronglyMeasurable)).measurable
  refine ⟨q, hqmeas, fun _ => rfl, ?_⟩
  filter_upwards [hgoodAE] with x hx
  intro hxU
  have hxconv : ∃ c, Tendsto (fun n => D n x) atTop (𝓝 c) := hx.resolve_left (not_not.mpr hxU)
  have hlim : Tendsto (fun n => D n x) atTop (𝓝 (q x)) := tendsto_nhds_limUnder hxconv
  apply hlim.congr'
  have hpU : ∀ᶠ n in atTop, x + h n • v ∈ U := by
    have hp : Tendsto (fun n => x + h n • v) atTop (𝓝 x) := by
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hh.smul_const v)
    exact hp.eventually (hU.mem_nhds hxU)
  have hmU : ∀ᶠ n in atTop, x - h n • v ∈ U := by
    have hm : Tendsto (fun n => x - h n • v) atTop (𝓝 x) := by
      simpa only [zero_smul, sub_zero] using tendsto_const_nhds.sub (hh.smul_const v)
    exact hm.eventually (hU.mem_nhds hxU)
  filter_upwards [hpU, hmU] with n hnP hnM
  simp only [D, F, indicator_of_mem hnP, indicator_of_mem hnM, indicator_of_mem hxU]

end DifferentialGeometry.Analysis.Calculus
end
end
-- ====== end DifferentialGeometry/Analysis/Convex/DirectionalSecondDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/LocalIntegrabilityTests.lean ======
section


open Set Filter
open scoped Topology

namespace MeasureTheory

theorem locallyIntegrableOn_of_integrable_mul_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    {q : E → ℝ} {U : Set E} {n : ℕ∞} (hU : IsOpen U)
    (hint : ∀ φ : E → ℝ, ContDiff ℝ n φ → HasCompactSupport φ →
      tsupport φ ⊆ U → (∀ x, 0 ≤ φ x) → Integrable (fun x => q x * φ x) μ) :
    LocallyIntegrableOn q U μ := by
  intro x hx
  obtain ⟨φ, hφU, hφsupp, hφ, hφrange, hφx⟩ :=
    exists_contDiff_tsupport_subset (n := n) (hU.mem_nhds hx)
  have hφnonneg : ∀ y, 0 ≤ φ y := fun y => (hφrange (mem_range_self y)).1
  have hprod := hint φ hφ hφsupp hφU hφnonneg
  let V : Set E := {y | 1 / 2 < φ y}
  have hV : IsOpen V := isOpen_lt continuous_const hφ.continuous
  have hxV : x ∈ V := by
    change 1 / 2 < φ x
    rw [hφx]
    norm_num
  refine ⟨V, nhdsWithin_le_nhds (hV.mem_nhds hxV), ?_⟩
  have hbound : Integrable (fun y => 2 * ‖q y * φ y‖) (μ.restrict V) :=
    (hprod.norm.const_mul 2).restrict
  have hqV : AEStronglyMeasurable q (μ.restrict V) := by
    apply ((hprod.aestronglyMeasurable.div₀
      hφ.continuous.aestronglyMeasurable).restrict).congr
    filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
    have hyφ : φ y ≠ 0 := ne_of_gt (lt_trans (by norm_num) (show 1 / 2 < φ y from hy))
    exact mul_div_cancel_right₀ (q y) hyφ
  refine hbound.mono' hqV ?_
  filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
  have hyφ : 1 / 2 < φ y := hy
  rw [norm_mul, Real.norm_of_nonneg (hφnonneg y)]
  calc
    ‖q y‖ = ‖q y‖ * 1 := (mul_one _).symm
    _ ≤ ‖q y‖ * (2 * φ y) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ = 2 * (‖q y‖ * φ y) := by ring

end MeasureTheory
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/LocalIntegrabilityTests.lean ======

-- ====== begin DifferentialGeometry/Analysis/Convex/DirectionalLocalIntegrability.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus

theorem exists_locallyIntegrableOn_directional_second_derivative_of_concave_sub_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {f : E → ℝ} {U : Set E} (hU : IsOpen U) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ConcaveOn ℝ U (fun x => f x - B x x / 2))
    (v : E) (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    ∃ q : E → ℝ, Measurable q ∧ LocallyIntegrableOn q U μ ∧
      (∀ x, q x = limUnder atTop (fun n =>
        (U.indicator f (x + h n • v) - 2 * U.indicator f x +
          U.indicator f (x - h n • v)) / (h n) ^ 2)) ∧
      ∀ᵐ x ∂μ, x ∈ U →
        Tendsto (fun n => (f (x + h n • v) - 2 * f x + f (x - h n • v)) / (h n) ^ 2)
          atTop (𝓝 (q x)) := by
  obtain ⟨q, hqmeas, hqeq, hqdiff⟩ :=
    exists_measurable_directional_second_derivative_of_concave_sub_quadratic
      (μ := μ) hU B hf v h hh hne
  refine ⟨q, hqmeas, ?_, hqeq, hqdiff⟩
  apply MeasureTheory.locallyIntegrableOn_of_integrable_mul_contDiff (n := 2) hU
  intro φ hφ hφsupp hφU hφnonneg
  exact
    (integrable_mul_and_integral_mul_fderiv_fderiv_le_of_concaveOn_sub_quadratic
    B hf hU hφ hφsupp hφU hφnonneg v h hh hne hqdiff).1

end DifferentialGeometry.Analysis.Calculus
end
end
-- ====== end DifferentialGeometry/Analysis/Convex/DirectionalLocalIntegrability.lean ======

-- ====== begin DifferentialGeometry/Analysis/Convex/DirectionalSecondDerivativeProduct.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus

theorem second_central_difference_le_of_concaveOn_sub_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ConcaveOn ℝ U (fun x => f x - B x x / 2))
    (x v : E) (r : ℝ) (hr : r ≠ 0) (hp : x + r • v ∈ U) (hm : x - r • v ∈ U) :
    (f (x + r • v) - 2 * f x + f (x - r • v)) / r ^ 2 ≤ B v v := by
  have hconc := hf.2 hp hm (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (x + r • v) + (1 / 2 : ℝ) • (x - r • v) = x := by
    module
  rw [hmid] at hconc
  simp only [smul_eq_mul, map_add, map_sub, map_smul,
    add_apply, sub_apply, smul_apply] at hconc
  apply (div_le_iff₀ (sq_pos_of_ne_zero hr)).mpr
  nlinarith [hconc]

theorem le_of_tendsto_second_central_difference_of_concaveOn_sub_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ConcaveOn ℝ U (fun x => f x - B x x / 2)) (hU : IsOpen U)
    {x : E} (hx : x ∈ U) (v : E) (h : ℕ → ℝ)
    (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) {q : ℝ}
    (hlim : Tendsto
      (fun n => (f (x + h n • v) - 2 * f x + f (x - h n • v)) / (h n) ^ 2)
      atTop (𝓝 q)) : q ≤ B v v := by
  apply le_of_tendsto hlim
  have hp : Tendsto (fun n => x + h n • v) atTop (𝓝 x) := by
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hh.smul_const v)
  have hm : Tendsto (fun n => x - h n • v) atTop (𝓝 x) := by
    simpa only [zero_smul, sub_zero] using tendsto_const_nhds.sub (hh.smul_const v)
  filter_upwards [hp.eventually (hU.mem_nhds hx), hm.eventually (hU.mem_nhds hx)] with n hn hm
  exact second_central_difference_le_of_concaveOn_sub_quadratic
    B hf x v (h n) (hne n) hn hm

theorem exists_measurable_directional_second_derivative_prod_of_concave_sub_quadratic
    {T E : Type*} [MeasurableSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure T} {μ : Measure E}
    [Measure.IsAddHaarMeasure μ] {f : T × E → ℝ} {S : Set T} {U : Set E}
    (hfmeas : Measurable f) (hS : MeasurableSet S) (hU : IsOpen U)
    (B : T → E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - B t x x / 2))
    (v : E) (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    ∃ q : T × E → ℝ, Measurable q ∧
      (∀ p, q p = limUnder atTop (fun n =>
        (U.indicator (fun x => f (p.1, x)) (p.2 + h n • v) -
          2 * U.indicator (fun x => f (p.1, x)) p.2 +
          U.indicator (fun x => f (p.1, x)) (p.2 - h n • v)) / (h n) ^ 2)) ∧
      (∀ t ∈ S, ∀ᵐ x ∂μ, x ∈ U → Tendsto
        (fun n => (f (t, x + h n • v) - 2 * f (t, x) + f (t, x - h n • v)) /
          (h n) ^ 2) atTop (𝓝 (q (t, x)))) ∧
      (∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Tendsto
        (fun n => (f (p.1, p.2 + h n • v) - 2 * f p + f (p.1, p.2 - h n • v)) /
          (h n) ^ 2) atTop (𝓝 (q p))) ∧
      ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → q p ≤ B p.1 v v := by
  classical
  let F : T × E → ℝ := (univ ×ˢ U).indicator f
  have hFmeas : Measurable F := hfmeas.indicator (MeasurableSet.univ.prod hU.measurableSet)
  let D : ℕ → T × E → ℝ := fun n p =>
    (F (p.1, p.2 + h n • v) - 2 * F p + F (p.1, p.2 - h n • v)) / (h n) ^ 2
  have hDmeas : ∀ n, Measurable (D n) := by
    intro n
    exact (((hFmeas.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub
      (measurable_const.mul hFmeas)).add
        (hFmeas.comp (measurable_fst.prodMk (measurable_snd.sub_const _)))).div_const _
  let q : T × E → ℝ := fun p => limUnder atTop (fun n => D n p)
  have hqmeas : Measurable q :=
    (StronglyMeasurable.limUnder fun n => (hDmeas n).stronglyMeasurable).measurable
  have hFslice : ∀ t x, F (t, x) = U.indicator (fun y => f (t, y)) x := by
    intro t x
    by_cases hx : x ∈ U <;> simp [F, hx]
  have hqeq : ∀ p, q p = limUnder atTop (fun n =>
      (U.indicator (fun x => f (p.1, x)) (p.2 + h n • v) -
        2 * U.indicator (fun x => f (p.1, x)) p.2 +
        U.indicator (fun x => f (p.1, x)) (p.2 - h n • v)) / (h n) ^ 2) := by
    intro p
    simp only [q, D, hFslice]
  have hslice : ∀ t ∈ S, ∀ᵐ x ∂μ, x ∈ U → Tendsto
      (fun n => (f (t, x + h n • v) - 2 * f (t, x) + f (t, x - h n • v)) /
        (h n) ^ 2) atTop (𝓝 (q (t, x))) := by
    intro t ht
    obtain ⟨q', _, _, hq'eq, hq'diff⟩ :=
      exists_locallyIntegrableOn_directional_second_derivative_of_concave_sub_quadratic
        (μ := μ) hU (B t) (hf t ht) v h hh hne
    have heq : ∀ x, q' x = q (t, x) := fun x => (hq'eq x).trans (hqeq (t, x)).symm
    simpa only [heq] using hq'diff
  have hrawmeas : ∀ n, Measurable (fun p : T × E =>
      (f (p.1, p.2 + h n • v) - 2 * f p + f (p.1, p.2 - h n • v)) / (h n) ^ 2) := by
    intro n
    exact (((hfmeas.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub
      (measurable_const.mul hfmeas)).add
        (hfmeas.comp (measurable_fst.prodMk (measurable_snd.sub_const _)))).div_const _
  have hprod : ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Tendsto
      (fun n => (f (p.1, p.2 + h n • v) - 2 * f p + f (p.1, p.2 - h n • v)) /
        (h n) ^ 2) atTop (𝓝 (q p)) := by
    apply (Measure.ae_prod_iff_ae_ae ((hS.prod hU.measurableSet).imp
      (measurableSet_tendsto_fun hrawmeas hqmeas))).mpr
    apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ S
    · filter_upwards [hslice t ht] with x hx using fun htx => hx htx.2
    · exact Eventually.of_forall fun x htx => (ht htx.1).elim
  refine ⟨q, hqmeas, hqeq, hslice, hprod, ?_⟩
  filter_upwards [hprod] with p hp
  intro hpSU
  exact le_of_tendsto_second_central_difference_of_concaveOn_sub_quadratic
    (B p.1) (hf p.1 hpSU.1) hU hpSU.2 v h hh hne (hp hpSU)

end DifferentialGeometry.Analysis.Calculus
end
end
-- ====== end DifferentialGeometry/Analysis/Convex/DirectionalSecondDerivativeProduct.lean ======
