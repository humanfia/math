-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/ImagePotential.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/SupportMargin.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/ImageHarmonic.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/LogKernelBoundary.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/RegularizerBoundary.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/LaplacianConvolution.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/RegularizerLaplacian.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Integration.Integral.CompactSupportDerivative
import Submission.DG.Analysis.Elliptic.ComplexPlane.LogarithmicPotential.FundamentalSolution
import Submission.DG.Analysis.Elliptic.ComplexPlane.LogarithmicPotential.Distribution
import Mathlib.Analysis.Complex.CauchyIntegral
import Submission.DG.Analysis.Elliptic.ComplexPlane.GreenIdentity
import Submission.DG.Analysis.Integration.Convolution.Laplacian

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/ImagePotential.lean ======
section




noncomputable section

open Set MeasureTheory Filter Metric
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis


def diskImagePotential (κ : ℂ → ℝ) (z : ℂ) : ℝ :=
  -(1 / (2 * Real.pi)) * ∫ w : ℂ, κ w * diskImageLogKernel w z



def diskRegularizerPotential (κ : ℂ → ℝ) (z : ℂ) : ℝ :=
  logarithmicPotential κ z + diskImagePotential κ z



theorem contDiffOn_weighted_diskImageLogKernel {κ : ℂ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ * R < 1)
    (hs : ∀ w ∈ tsupport κ, ‖w‖ ≤ ρ) :
    ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => κ q.2 * diskImageLogKernel q.2 q.1)
      (Metric.ball (0 : ℂ) R ×ˢ univ) := by
  intro q hq
  by_cases hw : q.2 ∈ tsupport κ
  · have hp : ‖q.2‖ * ‖q.1‖ < 1 :=
      (mul_le_mul_of_nonneg_right (hs q.2 hw) (norm_nonneg q.1)).trans_lt
        ((mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hq.1) hρ).trans hρR)
    have ho : IsOpen {p : ℂ × ℂ | ‖p.1‖ * ‖p.2‖ < 1} :=
      isOpen_lt (continuous_fst.norm.mul continuous_snd.norm) continuous_const
    have hi := (contDiffOn_diskImageLogKernel (q.2, q.1) hp).contDiffAt (ho.mem_nhds hp)
    have hswap : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (p.2, p.1)) q :=
      contDiffAt_snd.prodMk contDiffAt_fst
    exact ((hκ.contDiffAt.comp q contDiffAt_snd).mul (hi.comp q hswap)).contDiffWithinAt
  · have he : (fun p : ℂ × ℂ => κ p.2 * diskImageLogKernel p.2 p.1) =ᶠ[𝓝 q] 0 := by
      have hn : ∀ᶠ p : ℂ × ℂ in 𝓝 q, p.2 ∉ tsupport κ :=
        ((isClosed_tsupport κ).isOpen_compl.preimage continuous_snd).mem_nhds hw
      filter_upwards [hn] with p hp
      have hk : κ p.2 = 0 := by
        by_contra hne
        exact hp (subset_closure hne)
      simp only [hk, zero_mul, Pi.zero_apply]
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt



theorem contDiffOn_diskImagePotential {κ : ℂ → ℝ}
    (hc : HasCompactSupport κ) (hκ : ContDiff ℝ ∞ κ) {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ * R < 1) (hs : ∀ w ∈ tsupport κ, ‖w‖ ≤ ρ) :
    ContDiffOn ℝ ∞ (diskImagePotential κ) (Metric.ball (0 : ℂ) R) := by
  have hi := contDiffOn_planeIntegral_of_compact_support (K := tsupport κ)
    isOpen_ball hc (f := fun z w => κ w * diskImageLogKernel w z)
    (fun _ w _ hw => by
      have hk : κ w = 0 := by
        by_contra hne
        exact hw (subset_closure hne)
      simp only [hk, zero_mul])
    (contDiffOn_weighted_diskImageLogKernel hκ hρ hρR hs)
  exact contDiffOn_const.mul hi



theorem contDiffOn_diskRegularizerPotential {κ : ℂ → ℝ}
    (hc : HasCompactSupport κ) (hκ : ContDiff ℝ ∞ κ) {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ * R < 1) (hs : ∀ w ∈ tsupport κ, ‖w‖ ≤ ρ) :
    ContDiffOn ℝ ∞ (diskRegularizerPotential κ) (Metric.ball (0 : ℂ) R) :=
  (contDiff_logarithmicPotential hc hκ).contDiffOn.add
    (contDiffOn_diskImagePotential hc hκ hρ hρR hs)

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/ImagePotential.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/SupportMargin.lean ======
section




noncomputable section

open Set Metric
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis




theorem exists_disk_support_radii {κ : ℂ → ℝ}
    (hc : HasCompactSupport κ)
    (hs : tsupport κ ⊆ Metric.ball (0 : ℂ) 1) :
    ∃ ρ R : ℝ, 0 < ρ ∧ ρ < 1 ∧ 1 < R ∧ ρ * R < 1 ∧
      ∀ w ∈ tsupport κ, ‖w‖ ≤ ρ := by
  by_cases hn : (tsupport κ).Nonempty
  · obtain ⟨w, hw, hmax⟩ := hc.exists_isMaxOn hn continuous_norm.continuousOn
    have hwlt : ‖w‖ < 1 := by
      simpa only [mem_ball_zero_iff] using hs hw
    let ρ : ℝ := (‖w‖ + 1) / 2
    have hρpos : 0 < ρ := by
      dsimp [ρ]
      linarith [norm_nonneg w]
    have hρlt : ρ < 1 := by
      dsimp [ρ]
      linarith
    obtain ⟨R, hR1, hRinv⟩ := exists_between ((one_lt_inv₀ hρpos).2 hρlt)
    refine ⟨ρ, R, hρpos, hρlt, hR1, ?_, ?_⟩
    · calc
        ρ * R < ρ * ρ⁻¹ := mul_lt_mul_of_pos_left hRinv hρpos
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hρpos)
    · intro v hv
      have hwρ : ‖w‖ ≤ ρ := by
        dsimp [ρ]
        linarith
      exact (hmax hv).trans hwρ
  · refine ⟨1 / 2, 3 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro w hw
    exact (hn ⟨w, hw⟩).elim



theorem exists_contDiffOn_diskRegularizerPotential {κ : ℂ → ℝ}
    (hc : HasCompactSupport κ) (hκ : ContDiff ℝ ∞ κ)
    (hs : tsupport κ ⊆ Metric.ball (0 : ℂ) 1) :
    ∃ R : ℝ, 1 < R ∧
      ContDiffOn ℝ ∞ (diskRegularizerPotential κ) (Metric.ball (0 : ℂ) R) := by
  obtain ⟨ρ, R, hρ, _, hR, hρR, hsρ⟩ := exists_disk_support_radii hc hs
  exact ⟨R, hR, contDiffOn_diskRegularizerPotential hc hκ hρ hρR hsρ⟩

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/SupportMargin.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/ImageHarmonic.lean ======
section









noncomputable section

open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace

namespace DifferentialGeometry.Analysis



def diskImageComplexPotential (κ : ℂ → ℝ) (z : ℂ) : ℂ :=
  ∫ w : ℂ, (κ w : ℂ) * Complex.log (1 - conj w * z)


def diskImageComplexDerivative (κ : ℂ → ℝ) (z w : ℂ) : ℂ :=
  (κ w : ℂ) * ((1 - conj w * z)⁻¹ * (-conj w))



theorem diskImageComplexKernel_argument_mem_slitPlane {w z : ℂ}
    (h : ‖w‖ * ‖z‖ < 1) : 1 - conj w * z ∈ Complex.slitPlane := by
  have hn : ‖-(conj w * z)‖ < 1 := by
    simpa only [norm_neg, norm_mul, Complex.norm_conj] using h
  simpa only [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hn


theorem hasDerivAt_weighted_diskImageComplexKernel {κ : ℂ → ℝ} {w z : ℂ}
    (h : ‖w‖ * ‖z‖ < 1) :
    HasDerivAt (fun q : ℂ => (κ w : ℂ) * Complex.log (1 - conj w * q))
      (diskImageComplexDerivative κ z w) z := by
  have harg := ((hasDerivAt_id z).const_mul (conj w)).const_sub 1
  have hlog := (Complex.hasDerivAt_log
    (diskImageComplexKernel_argument_mem_slitPlane h)).comp (h := fun q : ℂ => 1 - conj w * q) z harg
  simpa only [diskImageComplexDerivative, Function.comp_apply, id_eq, neg_mul, mul_one] using!
    HasDerivAt.const_mul (κ w : ℂ) hlog



theorem continuousOn_weighted_diskImageComplexKernel {κ : ℂ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ * R < 1)
    (hs : ∀ w ∈ tsupport κ, ‖w‖ ≤ ρ) :
    ContinuousOn
      (fun q : ℂ × ℂ => (κ q.2 : ℂ) * Complex.log (1 - conj q.2 * q.1))
      (Metric.ball (0 : ℂ) R ×ˢ univ) := by
  intro q hq
  by_cases hw : q.2 ∈ tsupport κ
  · have hp : ‖q.2‖ * ‖q.1‖ < 1 :=
      (mul_le_mul_of_nonneg_right (hs q.2 hw) (norm_nonneg q.1)).trans_lt
        ((mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hq.1) hρ).trans hρR)
    have harg : ContinuousAt (fun p : ℂ × ℂ => 1 - conj p.2 * p.1) q := by fun_prop
    have hlog : ContinuousAt (fun p : ℂ × ℂ => Complex.log (1 - conj p.2 * p.1)) q :=
      harg.clog (diskImageComplexKernel_argument_mem_slitPlane hp)
    have hsource : ContinuousAt (fun p : ℂ × ℂ => (κ p.2 : ℂ)) q :=
      Complex.continuous_ofReal.continuousAt.comp
        (hκ.continuous.continuousAt.comp continuousAt_snd)
    exact (hsource.mul hlog).continuousWithinAt
  · have he : (fun p : ℂ × ℂ =>
        (κ p.2 : ℂ) * Complex.log (1 - conj p.2 * p.1)) =ᶠ[𝓝 q] 0 := by
      have hn : ∀ᶠ p : ℂ × ℂ in 𝓝 q, p.2 ∉ tsupport κ :=
        ((isClosed_tsupport κ).isOpen_compl.preimage continuous_snd).mem_nhds hw
      filter_upwards [hn] with p hp
      have hk : κ p.2 = 0 := by
        by_contra hne
        exact hp (subset_closure hne)
      simp only [hk, Complex.ofReal_zero, zero_mul, Pi.zero_apply]
    exact (continuousAt_const.congr_of_eventuallyEq he).continuousWithinAt


theorem continuousOn_diskImageComplexDerivative {κ : ℂ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ * R < 1)
    (hs : ∀ w ∈ tsupport κ, ‖w‖ ≤ ρ) :
    ContinuousOn (fun q : ℂ × ℂ => diskImageComplexDerivative κ q.1 q.2)
      (Metric.ball (0 : ℂ) R ×ˢ univ) := by
  intro q hq
  by_cases hw : q.2 ∈ tsupport κ
  · have hp : ‖q.2‖ * ‖q.1‖ < 1 :=
      (mul_le_mul_of_nonneg_right (hs q.2 hw) (norm_nonneg q.1)).trans_lt
        ((mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hq.1) hρ).trans hρR)
    have hne : 1 - conj q.2 * q.1 ≠ 0 := diskImageLogKernel_argument_ne_zero hp
    have hsource : ContinuousAt (fun p : ℂ × ℂ => (κ p.2 : ℂ)) q :=
      Complex.continuous_ofReal.continuousAt.comp
        (hκ.continuous.continuousAt.comp continuousAt_snd)
    have hden : ContinuousAt (fun p : ℂ × ℂ => 1 - conj p.2 * p.1) q := by fun_prop
    have hnum : ContinuousAt (fun p : ℂ × ℂ => -conj p.2) q := by fun_prop
    exact (hsource.mul (hden.inv₀ hne |>.mul hnum)).continuousWithinAt
  · have he : (fun p : ℂ × ℂ => diskImageComplexDerivative κ p.1 p.2) =ᶠ[𝓝 q] 0 := by
      have hn : ∀ᶠ p : ℂ × ℂ in 𝓝 q, p.2 ∉ tsupport κ :=
        ((isClosed_tsupport κ).isOpen_compl.preimage continuous_snd).mem_nhds hw
      filter_upwards [hn] with p hp
      have hk : κ p.2 = 0 := by
        by_contra hne
        exact hp (subset_closure hne)
      simp only [diskImageComplexDerivative, hk, Complex.ofReal_zero, zero_mul, Pi.zero_apply]
    exact (continuousAt_const.congr_of_eventuallyEq he).continuousWithinAt



theorem differentiableOn_diskImageComplexPotential {κ : ℂ → ℝ}
    (hc : HasCompactSupport κ) (hκ : ContDiff ℝ ∞ κ)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ * R < 1)
    (hs : ∀ w ∈ tsupport κ, ‖w‖ ≤ ρ) :
    DifferentiableOn ℂ (diskImageComplexPotential κ) (Metric.ball (0 : ℂ) R) := by
  intro z hz
  have hd := hasDerivAt_planeIntegral_of_compact_support_rclike
    (𝕜 := ℂ)
    (f := fun z w => (κ w : ℂ) * Complex.log (1 - conj w * z))
    (f' := diskImageComplexDerivative κ)
    isOpen_ball hc
    (fun _ w _ hw => by
      have hk : κ w = 0 := by
        by_contra hne
        exact hw (subset_closure hne)
      simp only [hk, Complex.ofReal_zero, zero_mul])
    (continuousOn_weighted_diskImageComplexKernel hκ hρ hρR hs)
    (continuousOn_diskImageComplexDerivative hκ hρ hρR hs)
    (fun q hq w => by
      by_cases hw : w ∈ tsupport κ
      · apply hasDerivAt_weighted_diskImageComplexKernel
        exact (mul_le_mul_of_nonneg_right (hs w hw) (norm_nonneg q)).trans_lt
          ((mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hq) hρ).trans hρR)
      · have hk : κ w = 0 := by
          by_contra hne
          exact hw (subset_closure hne)
        simpa only [hk, Complex.ofReal_zero, zero_mul, diskImageComplexDerivative] using
          hasDerivAt_const q (0 : ℂ))
    hz
  exact hd.differentiableAt.differentiableWithinAt



theorem integrable_weighted_diskImageComplexKernel {κ : ℂ → ℝ}
    (hc : HasCompactSupport κ) (hκ : ContDiff ℝ ∞ κ)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ * R < 1)
    (hs : ∀ w ∈ tsupport κ, ‖w‖ ≤ ρ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    Integrable (fun w : ℂ => (κ w : ℂ) * Complex.log (1 - conj w * z)) := by
  have hcont : Continuous (fun w : ℂ => (κ w : ℂ) * Complex.log (1 - conj w * z)) := by
    rw [← continuousOn_univ]
    exact ((continuousOn_weighted_diskImageComplexKernel hκ hρ hρR hs).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨hz, mem_univ _⟩) :)
  apply hcont.integrable_of_hasCompactSupport
  exact HasCompactSupport.intro hc fun w hw => by
    have hk : κ w = 0 := by
      by_contra hne
      exact hw (subset_closure hne)
    simp only [hk, Complex.ofReal_zero, zero_mul]



theorem diskImagePotential_eq_re_diskImageComplexPotential {κ : ℂ → ℝ}
    (hc : HasCompactSupport κ) (hκ : ContDiff ℝ ∞ κ)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ * R < 1)
    (hs : ∀ w ∈ tsupport κ, ‖w‖ ≤ ρ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    diskImagePotential κ z =
      -(1 / (2 * Real.pi)) * (diskImageComplexPotential κ z).re := by
  rw [diskImagePotential, diskImageComplexPotential]
  congr 1
  calc
    ∫ w : ℂ, κ w * diskImageLogKernel w z =
        ∫ w : ℂ, ((κ w : ℂ) * Complex.log (1 - conj w * z)).re := by
      apply integral_congr_ae
      filter_upwards with w
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.log_re, diskImageLogKernel]
    _ = (∫ w : ℂ, (κ w : ℂ) * Complex.log (1 - conj w * z)).re :=
      integral_re (integrable_weighted_diskImageComplexKernel hc hκ hρ hρR hs hz)



theorem harmonicAt_diskImagePotential {κ : ℂ → ℝ}
    (hc : HasCompactSupport κ) (hκ : ContDiff ℝ ∞ κ)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ * R < 1)
    (hs : ∀ w ∈ tsupport κ, ‖w‖ ≤ ρ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    HarmonicAt (diskImagePotential κ) z := by
  have hanalytic : AnalyticAt ℂ (diskImageComplexPotential κ) z :=
    (differentiableOn_diskImageComplexPotential hc hκ hρ hρR hs).analyticAt
      (isOpen_ball.mem_nhds hz)
  have heq : Filter.EventuallyEq (nhds z) (diskImagePotential κ)
      (-(1 / (2 * Real.pi)) • fun q : ℂ => (diskImageComplexPotential κ q).re) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with q hq
    simpa only [Pi.smul_apply, smul_eq_mul] using
      diskImagePotential_eq_re_diskImageComplexPotential hc hκ hρ hρR hs hq
  exact (harmonicAt_congr_nhds heq).2
    (hanalytic.harmonicAt_re.const_smul (c := -(1 / (2 * Real.pi))))


theorem laplacian_diskImagePotential {κ : ℂ → ℝ}
    (hc : HasCompactSupport κ) (hκ : ContDiff ℝ ∞ κ)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ * R < 1)
    (hs : ∀ w ∈ tsupport κ, ‖w‖ ≤ ρ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    Laplacian.laplacian (diskImagePotential κ) z = 0 :=
  (harmonicAt_diskImagePotential hc hκ hρ hρR hs hz).2.self_of_nhds



theorem exists_harmonicOnNhd_diskImagePotential {κ : ℂ → ℝ}
    (hc : HasCompactSupport κ) (hκ : ContDiff ℝ ∞ κ)
    (hs : tsupport κ ⊆ Metric.ball (0 : ℂ) 1) :
    ∃ R : ℝ, 1 < R ∧ HarmonicOnNhd (diskImagePotential κ) (Metric.ball (0 : ℂ) R) := by
  obtain ⟨ρ, R, hρ, _, hR, hρR, hsρ⟩ := exists_disk_support_radii hc hs
  exact ⟨R, hR, fun _ hz => harmonicAt_diskImagePotential hc hκ hρ hρR hsρ hz⟩

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/ImageHarmonic.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/LogKernelBoundary.lean ======
section




noncomputable section

open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace

namespace DifferentialGeometry.Analysis


theorem disk_log_boundary_denominator {w z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - conj w * z‖ ^ 2 = ‖z - w‖ ^ 2 := by
  have hzs : z.re * z.re + z.im * z.im = 1 := by
    simpa only [Complex.normSq_apply, hz, one_pow] using (Complex.normSq_eq_norm_sq z)
  have hm := congrArg (fun x : ℝ => x * (w.re * w.re + w.im * w.im)) hzs
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  nlinarith [hm]


theorem disk_log_boundary_numerator {w z : ℂ} (hz : ‖z‖ = 1) :
    inner ℝ (z - w) z + inner ℝ (1 - conj w * z) (-(conj w * z)) = ‖z - w‖ ^ 2 := by
  have hzs : z.re * z.re + z.im * z.im = 1 := by
    simpa only [Complex.normSq_apply, hz, one_pow] using (Complex.normSq_eq_norm_sq z)
  have hm := congrArg (fun x : ℝ => x * (w.re * w.re + w.im * w.im)) hzs
  simp only [real_inner_eq_re_inner ℂ, RCLike.inner_apply, RCLike.re_eq_complex_re, Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  nlinarith [hm]




theorem hasDerivAt_diskNeumannLogKernel_radial {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ = 1) :
    HasDerivAt (fun r : ℝ => diskNeumannLogKernel w (r • z)) 1 1 := by
  have hzw : z - w ≠ 0 := by
    intro he
    have h := congrArg norm (sub_eq_zero.mp he)
    linarith
  have himage : 1 - conj w * z ≠ 0 :=
    diskImageLogKernel_argument_ne_zero (by simpa only [hz, mul_one] using hw)
  have hr : HasDerivAt (fun r : ℝ => r • z) z 1 := by
    simpa only [one_smul, id_eq] using! (hasDerivAt_id (1 : ℝ)).smul_const z
  have h₁ := hasDerivAt_log_norm_complex (hr.sub_const w)
    (show (1 : ℝ) • z - w ≠ 0 by simpa only [one_smul] using hzw)
  have h₂ := hasDerivAt_log_norm_complex ((hr.const_mul (conj w)).const_sub 1)
    (show 1 - conj w * ((1 : ℝ) • z) ≠ 0 by simpa only [one_smul] using himage)
  have hsum := h₁.add h₂
  simp only [one_smul] at hsum
  have hden : ‖z - w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hzw)
  have hvalue : inner ℝ (z - w) z / ‖z - w‖ ^ 2 +
      inner ℝ (1 - conj w * z) (-(conj w * z)) / ‖1 - conj w * z‖ ^ 2 = 1 := by
    rw [disk_log_boundary_denominator hz, ← add_div, disk_log_boundary_numerator hz,
      div_self hden]
  rw [hvalue] at hsum
  exact hsum

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/LogKernelBoundary.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/RegularizerBoundary.lean ======
section




noncomputable section

open Set MeasureTheory Filter Metric
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis




theorem contDiffOn_weighted_diskNeumannLogKernel_radial {κ : ℂ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ * R < 1)
    (hs : ∀ w ∈ tsupport κ, ‖w‖ ≤ ρ) {z : ℂ} (hz : ‖z‖ = 1) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × ℂ => κ q.2 * diskNeumannLogKernel q.2 (q.1 • z))
      (Ioo ρ R ×ˢ univ) := by
  intro q hq
  by_cases hw : q.2 ∈ tsupport κ
  · have hrpos : 0 < q.1 := hρ.trans hq.1.1
    have hrnorm : ‖q.1 • z‖ = q.1 := by
      rw [norm_smul, hz, mul_one, Real.norm_eq_abs, abs_of_pos hrpos]
    have hfirst_ne : q.1 • z - q.2 ≠ 0 := by
      intro he
      have heq := congrArg norm (sub_eq_zero.mp he)
      rw [hrnorm] at heq
      have hlt : ρ < ‖q.2‖ := by
        rw [← heq]
        exact hq.1.1
      exact (not_le_of_gt hlt) (hs q.2 hw)
    have hlinear : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => p.1 • z - p.2) q :=
      (contDiffAt_fst.smul_const z).sub contDiffAt_snd
    have hfirst : ContDiffAt ℝ ∞
        (fun p : ℝ × ℂ => Real.log ‖p.1 • z - p.2‖) q :=
      (hlinear.norm ℝ hfirst_ne).log (norm_ne_zero_iff.mpr hfirst_ne)
    have hp : ‖q.2‖ * ‖q.1 • z‖ < 1 := by
      rw [hrnorm]
      exact (mul_le_mul_of_nonneg_right (hs q.2 hw) hrpos.le).trans_lt
        ((mul_lt_mul_of_pos_left hq.1.2 hρ).trans hρR)
    have ho : IsOpen {p : ℂ × ℂ | ‖p.1‖ * ‖p.2‖ < 1} :=
      isOpen_lt (continuous_fst.norm.mul continuous_snd.norm) continuous_const
    have hi := (contDiffOn_diskImageLogKernel (q.2, q.1 • z) hp).contDiffAt
      (ho.mem_nhds hp)
    have hparam : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => (p.2, p.1 • z)) q :=
      contDiffAt_snd.prodMk (contDiffAt_fst.smul_const z)
    have himage_comp := hi.comp q hparam
    have himage : ContDiffAt ℝ ∞
        (fun p : ℝ × ℂ => diskImageLogKernel p.2 (p.1 • z)) q := by
      simpa only [Function.comp_apply] using! himage_comp
    exact ((hκ.contDiffAt.comp q contDiffAt_snd).mul
      (hfirst.add himage)).contDiffWithinAt
  · have he : (fun p : ℝ × ℂ => κ p.2 * diskNeumannLogKernel p.2 (p.1 • z)) =ᶠ[𝓝 q] 0 := by
      have hn : ∀ᶠ p : ℝ × ℂ in 𝓝 q, p.2 ∉ tsupport κ :=
        ((isClosed_tsupport κ).isOpen_compl.preimage continuous_snd).mem_nhds hw
      filter_upwards [hn] with p hp
      have hk : κ p.2 = 0 := by
        by_contra hne
        exact hp (subset_closure hne)
      simp only [hk, zero_mul, Pi.zero_apply]
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt



theorem diskRegularizerPotential_eq_kernel_integral {κ : ℂ → ℝ}
    (hc : HasCompactSupport κ) (hκ : ContDiff ℝ ∞ κ)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ * R < 1)
    (hs : ∀ w ∈ tsupport κ, ‖w‖ ≤ ρ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) R) :
    diskRegularizerPotential κ z =
      -(1 / (2 * Real.pi)) * ∫ w : ℂ, κ w * diskNeumannLogKernel w z := by
  have hsing : Integrable (fun w : ℂ => κ w * Real.log ‖z - w‖) :=
    (hc.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hκ.continuous
      locallyIntegrable_log_norm_complex z).integrable
  have hjoint := contDiffOn_weighted_diskImageLogKernel hκ hρ hρR hs
  have himage_cont : Continuous (fun w : ℂ => κ w * diskImageLogKernel w z) := by
    rw [← continuousOn_univ]
    exact (hjoint.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun w _ => ⟨hz, mem_univ w⟩) :)
  have himage_support : HasCompactSupport (fun w : ℂ => κ w * diskImageLogKernel w z) := by
    refine hc.mono ?_
    intro w
    contrapose!
    intro hw
    simp [hw]
  have himage : Integrable (fun w : ℂ => κ w * diskImageLogKernel w z) :=
    himage_cont.integrable_of_hasCompactSupport himage_support
  rw [diskRegularizerPotential, logarithmicPotential, diskImagePotential]
  simp_rw [diskNeumannLogKernel, mul_add]
  rw [integral_add hsing himage]
  ring



theorem hasDerivAt_diskRegularizerPotential_radial {κ : ℂ → ℝ}
    (hc : HasCompactSupport κ) (hκ : ContDiff ℝ ∞ κ)
    (hs : tsupport κ ⊆ Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : ‖z‖ = 1) :
    HasDerivAt (fun r : ℝ => diskRegularizerPotential κ (r • z))
      (-(1 / (2 * Real.pi)) * ∫ w : ℂ, κ w) 1 := by
  obtain ⟨ρ, R, hρ, hρ1, hR, hρR, hsρ⟩ := exists_disk_support_radii hc hs
  have hjoint := contDiffOn_weighted_diskNeumannLogKernel_radial hκ hρ hρR hsρ hz
  have hint := hasDerivAt_planeIntegral_of_compact_support
    (f := fun r w => κ w * diskNeumannLogKernel w (r • z))
    isOpen_Ioo hc
    (fun _ w _ hw => by
      have hk : κ w = 0 := by
        by_contra hne
        exact hw (subset_closure hne)
      simp only [hk, zero_mul])
    (hjoint.of_le (by norm_num))
    (show (1 : ℝ) ∈ Ioo ρ R from ⟨hρ1, hR⟩)
  have hderiv : (∫ w : ℂ,
      deriv (fun r : ℝ => κ w * diskNeumannLogKernel w (r • z)) 1) =
      ∫ w : ℂ, κ w := by
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by
      by_cases hw : w ∈ tsupport κ
      · have hw1 : ‖w‖ < 1 := by
          simpa only [mem_ball_zero_iff] using hs hw
        simpa using (HasDerivAt.const_mul (κ w)
          (hasDerivAt_diskNeumannLogKernel_radial hw1 hz)).deriv
      · have hk : κ w = 0 := by
          by_contra hne
          exact hw (subset_closure hne)
        simp [hk]
  rw [hderiv] at hint
  have hscaled := HasDerivAt.const_mul (-(1 / (2 * Real.pi))) hint
  apply hscaled.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hρ1, hR⟩] with r hr
  have hrpos : 0 < r := hρ.trans hr.1
  have hrball : r • z ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_smul, hz, mul_one, Real.norm_eq_abs, abs_of_pos hrpos]
    exact hr.2
  exact diskRegularizerPotential_eq_kernel_integral hc hκ hρ hρR hsρ hrball



theorem hasDerivAt_diskRegularizerPotential_radial_eq_neg_one {κ : ℂ → ℝ}
    (hc : HasCompactSupport κ) (hκ : ContDiff ℝ ∞ κ)
    (hs : tsupport κ ⊆ Metric.ball (0 : ℂ) 1)
    (hmass : ∫ w : ℂ, κ w = 2 * Real.pi) {z : ℂ} (hz : ‖z‖ = 1) :
    HasDerivAt (fun r : ℝ => diskRegularizerPotential κ (r • z)) (-1) 1 := by
  convert hasDerivAt_diskRegularizerPotential_radial hc hκ hs hz using 1
  rw [hmass]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/RegularizerBoundary.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/LaplacianConvolution.lean ======
section




noncomputable section

open Set MeasureTheory InnerProductSpace
open scoped Topology ContDiff Convolution

namespace DifferentialGeometry.Analysis



theorem fderiv_convolution_smooth_right_apply {k f : ℂ → ℝ}
    (hk : LocallyIntegrable k volume) (hc : HasCompactSupport f)
    (hf : ContDiff ℝ 1 f) (z v : ℂ) :
    fderiv ℝ (k ⋆[ContinuousLinearMap.mul ℝ ℝ] f) z v =
      (k ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun q => fderiv ℝ f q v)) z := by
  rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hk hf z).fderiv]
  exact convolution_precompR_apply _ hk (hc.fderiv ℝ)
    (hf.continuous_fderiv (by norm_num)) z v



theorem laplacian_convolution_smooth_right {k f : ℂ → ℝ}
    (hk : LocallyIntegrable k volume) (hc : HasCompactSupport f)
    (hf : ContDiff ℝ 2 f) (z : ℂ) :
    Laplacian.laplacian (k ⋆[ContinuousLinearMap.mul ℝ ℝ] f) z =
      (k ⋆[ContinuousLinearMap.mul ℝ ℝ] Laplacian.laplacian f) z := by
  exact MeasureTheory.laplacian_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hk hc hf z

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/LaplacianConvolution.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/RegularizerLaplacian.lean ======
section




noncomputable section

open Set MeasureTheory InnerProductSpace
open scoped Topology ContDiff Convolution

namespace DifferentialGeometry.Analysis



theorem logarithmicPotential_eq_convolution (κ : ℂ → ℝ) :
    logarithmicPotential κ = -(1 / (2 * Real.pi)) •
      ((fun z : ℂ => Real.log ‖z‖) ⋆[ContinuousLinearMap.mul ℝ ℝ] κ) := by
  funext z
  change -(1 / (2 * Real.pi)) *
      (κ ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun z : ℂ => Real.log ‖z‖)) z = _
  rw [convolution_eq_swap]
  simp only [Pi.smul_apply, smul_eq_mul, convolution_def, ContinuousLinearMap.mul_apply']
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  exact mul_comm _ _



theorem laplacian_logarithmicPotential {κ : ℂ → ℝ}
    (hc : HasCompactSupport κ) (hκ : ContDiff ℝ 2 κ) (z : ℂ) :
    Laplacian.laplacian (logarithmicPotential κ) z = -κ z := by
  let k : ℂ → ℝ := fun w => Real.log ‖w‖
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hconv : ContDiff ℝ 2 (k ⋆[L] κ) :=
    hc.contDiff_convolution_right L locallyIntegrable_log_norm_complex hκ
  have htest : HasCompactSupport (fun w : ℂ => κ (z - w)) :=
    hc.comp_homeomorph (Homeomorph.subLeft z)
  have hsmooth : ContDiff ℝ 2 (fun w : ℂ => κ (z - w)) :=
    hκ.comp (contDiff_const.sub contDiff_id)
  have hfund := integral_log_norm_mul_laplacian htest hsmooth
  simp only [laplacian_comp_const_sub, sub_zero] at hfund
  rw [logarithmicPotential_eq_convolution, laplacian_smul _ hconv.contDiffAt,
    laplacian_convolution_smooth_right locallyIntegrable_log_norm_complex hc hκ]
  change -(1 / (2 * Real.pi)) *
    (∫ w : ℂ, Real.log ‖w‖ * Laplacian.laplacian κ (z - w)) = -κ z
  rw [hfund]
  field_simp



theorem laplacian_diskRegularizerPotential {κ : ℂ → ℝ}
    (hc : HasCompactSupport κ) (hκ : ContDiff ℝ ∞ κ)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ * R < 1)
    (hs : ∀ w ∈ tsupport κ, ‖w‖ ≤ ρ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    Laplacian.laplacian (diskRegularizerPotential κ) z = -κ z := by
  have hfirst : ContDiffAt ℝ 2 (logarithmicPotential κ) z :=
    (contDiff_logarithmicPotential hc hκ).contDiffAt.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have himage : ContDiffAt ℝ 2 (diskImagePotential κ) z :=
    ((contDiffOn_diskImagePotential hc hκ hρ hρR hs z hz).contDiffAt
      (Metric.isOpen_ball.mem_nhds hz)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  change Laplacian.laplacian (logarithmicPotential κ + diskImagePotential κ) z = _
  rw [hfirst.laplacian_add himage, laplacian_logarithmicPotential hc
    (hκ.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)),
    laplacian_diskImagePotential hc hκ hρ hρR hs hz, add_zero]



theorem exists_diskRegularizer_poisson_neighborhood {κ : ℂ → ℝ}
    (hc : HasCompactSupport κ) (hκ : ContDiff ℝ ∞ κ)
    (hs : tsupport κ ⊆ Metric.ball (0 : ℂ) 1) :
    ∃ R : ℝ, 1 < R ∧
      ContDiffOn ℝ ∞ (diskRegularizerPotential κ) (Metric.ball (0 : ℂ) R) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, Laplacian.laplacian (diskRegularizerPotential κ) z = -κ z := by
  obtain ⟨ρ, R, hρ, _, hR, hρR, hsρ⟩ := exists_disk_support_radii hc hs
  exact ⟨R, hR, contDiffOn_diskRegularizerPotential hc hκ hρ hρR hsρ,
    fun _ hz => laplacian_diskRegularizerPotential hc hκ hρ hρR hsρ hz⟩

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/RegularizerLaplacian.lean ======
