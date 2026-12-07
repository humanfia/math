-- Adapted from this LOT tree, o008/x0033 at 46a7429, InfinitesimalGauge.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianEnergy
import Submission.Lib.FramedDiracContinuation.DiracCollar

/-! # Infinitesimal gauge directions at a monopole critical point -/

noncomputable section

namespace Submission.Obl.Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.SpinorFrame (cliffL cliffL_apply)
open MeasureTheory
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M]

/-- Leibniz formula for multiplication of a spinor by a real function. -/
theorem dirac_smul_at (f : Frame I M) (B : M → Fin 3 → ℝ) {z : M → ℝ} {s : M → Spinor}
    {x : M} (hz : MDifferentiableAt I 𝓘(ℝ) z x) (hs : MDifferentiableAt I 𝓘(ℝ,Spinor) s x) :
    f.dirac B (fun y => z y • s y) x =
      (∑ j, f.deriv j z x • cliff j (s x)) + z x • f.dirac B s x :=
  Submission.Lib.FramedDiracContinuation.dirac_smul_at f B hz hs

theorem dirac_smul (f : Frame I M) (B : M → Fin 3 → ℝ) {z : M → ℝ} {s : M → Spinor}
    (hz : ContMDiff I 𝓘(ℝ) ∞ z) (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (x : M) :
    f.dirac B (fun y => z y • s y) x =
      (∑ j, f.deriv j z x • cliff j (s x)) + z x • f.dirac B s x :=
  dirac_smul_at f B (hz.mdifferentiable (by simp) x) (hs.mdifferentiable (by simp) x)

/-- An infinitesimal unitary change of gauge with generator z and rescaled spinor Φ. -/
def gauge (f : Frame I M) (Φ : M → Spinor) (z : M → ℝ) (x : M) : Variation :=
  (fun j => -f.deriv j z x, z x • (Complex.I • Φ x), 0)

/-- The corresponding test section in the scalar block of the extended Hessian. -/
def scalar (z : M → ℝ) (x : M) : Variation := (0, 0, z x)

omit [IsManifold I ∞ M] in
private theorem smooth_i_smul {Φ : M → Spinor} (hΦ : ContMDiff I 𝓘(ℝ,Spinor) ∞ Φ) :
    ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun x => Complex.I • Φ x) :=
  (((Complex.I • ContinuousLinearMap.id ℂ Spinor).restrictScalars ℝ).contDiff.contMDiff.comp hΦ)

theorem gauge_smooth (f : Frame I M) {Φ : M → Spinor} {z : M → ℝ}
    (hΦ : ContMDiff I 𝓘(ℝ,Spinor) ∞ Φ) (hz : ContMDiff I 𝓘(ℝ) ∞ z) :
    ContMDiff I 𝓘(ℝ,Variation) ∞ (gauge f Φ z) :=
  (contMDiff_pi_module_iff.mpr (fun j => (frame_deriv_smooth f hz j).neg)).prodMk_space
    ((hz.smul (smooth_i_smul hΦ)).prodMk_space contMDiff_const)

omit [IsManifold I ∞ M] in
private theorem scalar_smooth {z : M → ℝ} (hz : ContMDiff I 𝓘(ℝ) ∞ z) :
    ContMDiff I 𝓘(ℝ,Variation) ∞ (scalar z) :=
  contMDiff_const.prodMk_space (contMDiff_const.prodMk_space hz)

private theorem deriv_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Frame I M) (j : Fin 3) (v : V) (x : M) : f.deriv j (fun _ => v) x = 0 := by
  simp only [Frame.deriv, mfderiv_const]
  rfl

variable [MeasurableSpace M] {a h : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

def scaledSpinor (r : ℝ) (u : Configuration I M) (x : M) : Spinor :=
  Real.sqrt (2*r) • u.spinor x

/-- The scalar column of the endpoint Hessian is the infinitesimal gauge action. -/
theorem hessian_scalar (r : ℝ) (u : Configuration I M) (z : M → ℝ) (x : M) :
    hessian g r u 1 (scalar z) x = gauge g.frame (scaledSpinor r u) z x := by
  have hc (j : Fin 3) : cliff j 0 = 0 := (cliffL_apply j 0).symm.trans (map_zero _)
  simp [hessian, scalar, gauge, scaledSpinor, Frame.curl, Frame.divergence, Frame.dirac,
    deriv_const, realPair, hc, RCLike.real_smul_eq_coe_smul (K := ℂ) (z x), smul_smul, mul_comm (z x : ℂ) Complex.I, mul_assoc]

private theorem mixed_phase_pair (Φ : Spinor) (z : ℝ) (j : Fin 3) :
    realPair (Complex.I • cliff j Φ) (z • (Complex.I • Φ)) = 0 := by
  fin_cases j <;> norm_num [cliff,realPair,Complex.add_re,Complex.mul_re,Complex.mul_im,
    smul_eq_mul] <;> ring

private theorem i_phase_pair (Φ : Spinor) (z : ℝ) :
    realPair (Complex.I • Φ) (z • (Complex.I • Φ)) = z * realPair Φ Φ := by
  norm_num [realPair, Complex.add_re, Complex.mul_re, Complex.mul_im, smul_eq_mul]
  ring

variable [FiniteDimensional ℝ E] [I.Boundaryless]

omit [MeasurableSpace M] in
private theorem curl_neg_grad (f : Frame I M) {z : M → ℝ} (hz : ContMDiff I 𝓘(ℝ) ∞ z)
    (x : M) (j : Fin 3) : f.curl (fun y k => -f.deriv k z y) x j = 0 := by
  have hn (i k : Fin 3) : f.deriv i (fun y => -f.deriv k z y) x = -f.deriv i (f.deriv k z) x :=
    frame_deriv_linear f (-ContinuousLinearMap.id ℝ ℝ) (frame_deriv_smooth f hz k) i x
  have he := frame_deriv_commutator f hz (j+1) (j+2) x
  simp only [Frame.curl, hn, mul_neg, Finset.sum_neg_distrib]
  simp only [smul_eq_mul] at he
  linarith only [he]

/-- At a critical point the Hessian maps a gauge variation entirely into the scalar
block. Its scalar entry is the gauge Laplacian with potential equal to the spinor mass. -/
theorem hessian_gauge {r : ℝ} {u : Configuration I M} (hu : Solves g h r u)
    {z : M → ℝ} (hz : ContMDiff I 𝓘(ℝ) ∞ z) (x : M) :
    hessian g r u 1 (gauge g.frame (scaledSpinor r u) z) x =
      scalar (fun y => g.frame.divergence (fun p j => -g.frame.deriv j z p) y +
        z y * realPair (scaledSpinor r u y) (scaledSpinor r u y)) x := by
  let Φ := scaledSpinor r u
  have hΦ : ContMDiff I 𝓘(ℝ,Spinor) ∞ Φ :=
    (Real.sqrt (2*r) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hu.1
  let B := g.frame.components u.potential
  have hg : ∀ y, g.frame.dirac B Φ y = 0 := by
    intro y
    change g.frame.dirac B (fun y => Real.sqrt (2*r) • u.spinor y) y = 0
    rw [dirac_smul g.frame B (z := fun _ => Real.sqrt (2*r)) contMDiff_const hu.1]
    simp only [B, deriv_const, zero_smul, Finset.sum_const_zero, hu.2.2.1 y, smul_zero, add_zero]
  have hI : g.frame.dirac B (fun y => Complex.I • Φ y) x = 0 := by
    rw [ContactSpinConnection.dirac_complex_smul g.frame B hΦ, hg, smul_zero]
  have hcl (j : Fin 3) : cliff j (Complex.I • Φ x) = Complex.I • cliff j (Φ x) :=
    by simpa only [cliffL_apply] using (cliffL j).map_smul Complex.I (Φ x)
  apply Prod.ext
  · funext j
    simp only [hessian, one_mul, gauge, mixed_phase_pair, curl_neg_grad g.frame hz, scalar,
      deriv_const, Pi.zero_apply,
      add_zero, sub_zero, scaledSpinor]
  · apply Prod.ext
    · change g.frame.dirac (fun y j => 1 * B y j) (fun y => z y • (Complex.I • Φ y)) x +
        (∑ j, -g.frame.deriv j z x • (Complex.I • cliff j ((1 * Real.sqrt (2*r)) • u.spinor x))) +
        (Complex.I * ((0:ℝ):ℂ)) • ((1 * Real.sqrt (2*r)) • u.spinor x) = 0
      simp only [one_mul, show Real.sqrt (2*r) • u.spinor x = Φ x from rfl,
        dirac_smul g.frame B hz (smooth_i_smul hΦ), hI, smul_zero, add_zero,
        Complex.ofReal_zero, mul_zero, zero_smul, hcl, neg_smul, Finset.sum_neg_distrib]
      abel
    · simp only [hessian, gauge, scalar, one_mul, i_phase_pair, scaledSpinor]

variable [T2Space M] [CompactSpace M] [BorelSpace M]

/-- The pointwise infinitesimal gauge action of the scalar component of a zero mode
vanishes. In particular its differential vanishes even at zeros of the spinor. -/
theorem gauge_of_kernel_eq_zero {r : ℝ} {u : Configuration I M} (hu : Solves g h r u)
    {v : M → Variation} (hv : Eigen g r u 1 0 v) :
    gauge g.frame (scaledSpinor r u) (fun y => (v y).2.2) = 0 := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let : g.vol.IsOpenPosMeasure := framed_volume_open_pos g
  let z (x : M) := (v x).2.2
  let w := gauge g.frame (scaledSpinor r u) z
  let H₁ := hessian g r u 1
  have hz : ContMDiff I 𝓘(ℝ) ∞ z :=
    ((ContinuousLinearMap.snd ℝ Spinor ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ))).contDiff.contMDiff.comp hv.1
  have hΦ : ContMDiff I 𝓘(ℝ,Spinor) ∞ (scaledSpinor r u) :=
    (Real.sqrt (2*r) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hu.1
  have hw : ContMDiff I 𝓘(ℝ,Variation) ∞ w := gauge_smooth _ hΦ hz
  have hH : ContMDiff I 𝓘(ℝ,Variation) ∞ (H₁ w) := HessianEnergy.hessian_smooth g hu.1 r 1 hw
  have test {p : M → Variation} (hp : ContMDiff I 𝓘(ℝ,Variation) ∞ p) :
      (∫ x, HessianEnergy.pair (H₁ p x) (w x) ∂g.vol) =
        ∫ x, HessianEnergy.pair (p x) (H₁ w x) ∂g.vol := by
    have hP : ContMDiff I 𝓘(ℝ,Variation) ∞ (H₁ p) := HessianEnergy.hessian_smooth g hu.1 r 1 hp
    have hi {p q : M → Variation} (hp : Continuous p) (hq : Continuous q) :
        Integrable (fun x => HessianEnergy.pair (p x) (q x)) g.vol :=
      ((HessianEnergy.pair.continuous.comp hp).clm_apply hq).integrable_of_hasCompactSupport (.of_compactSpace _)
    apply sub_eq_zero.mp
    rw [← integral_sub (hi hP.continuous hw.continuous) (hi hp.continuous hH.continuous)]
    simp only [HessianEnergy.pair_value]
    exact framed_hessian_green g r u 1 hp hw
  have hp (x : M) : HessianEnergy.pair (scalar z x) (H₁ w x) = HessianEnergy.pair (v x) (H₁ w x) := by
    change HessianEnergy.pair _ (hessian g r u 1 (gauge _ _ z) x) = _
    rw [show H₁ w x = hessian g r u 1 (gauge _ _ z) x from rfl, hessian_gauge g hu hz]
    simp [HessianEnergy.pair_value, variationPair, scalar, realPair, z]
  have hn (x : M) : H₁ v x = 0 := (hv.2 x).trans (zero_smul _ _)
  have hsc (x : M) : H₁ (scalar z) x = w x := hessian_scalar g r u z x
  have hi : (∫ x, HessianEnergy.pair (w x) (w x) ∂g.vol) = 0 := by
    calc
      _ = ∫ x, HessianEnergy.pair (scalar z x) (H₁ w x) ∂g.vol := by
        simpa only [hsc] using test (scalar_smooth hz)
      _ = ∫ x, HessianEnergy.pair (v x) (H₁ w x) ∂g.vol := integral_congr_ae (.of_forall hp)
      _ = ∫ x, HessianEnergy.pair (H₁ v x) (w x) ∂g.vol := (test hv.1).symm
      _ = 0 := by simp [hn]
  have hc := (HessianEnergy.pair.continuous.comp hw.continuous).clm_apply hw.continuous
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => HessianEnergy.pair_nonneg (w x))
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).mp hi
  have he := Measure.eq_of_ae_eq hae hc continuous_zero
  exact funext fun x => (HessianEnergy.pair_eq_zero _).mp (congrFun he x)

open Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_in_double box_open)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] in
/-- Zero derivatives along the three basis fields give a locally constant function. -/
theorem locallyConstant_of_frame_deriv_zero (c : BoxCover I M) (f : Frame I M) {z : M → ℝ}
    (hz : ContMDiff I 𝓘(ℝ) ∞ z) (hd : ∀ x j, f.deriv j z x = 0) : IsLocallyConstant z := by
  have hdiff (x : M) : mfderiv I 𝓘(ℝ) z x = 0 := by
    ext v
    rw [← f.expand x v, map_sum]
    unfold Frame.deriv at hd
    simp only [map_smul, hd]
    change ∑ j, f.covec j x v * (0 : ℝ) = 0
    simp
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  obtain ⟨i,p,hp,rfl⟩ := c.covers x
  let e := c.chart i
  have he {q : BoxSpace} (hq : q ∈ box) := c.smooth i q (box_in_double hq)
  refine ⟨e '' box, e.isOpen_image_of_subset_source box_open (fun q hq => (he hq).1), ⟨p,hp,rfl⟩, ?_⟩
  rintro _ ⟨q,hq,rfl⟩
  have hh {w : BoxSpace} (hw : w ∈ box) : HasFDerivAt (z ∘ e) (0 : BoxSpace →L[ℝ] ℝ) w := by
    have H := ((hz (e w)).mdifferentiableAt (by simp)).hasMFDerivAt.comp w
      ((he hw).2.1.mdifferentiableAt (by simp)).hasMFDerivAt
    have H' := H.hasFDerivAt
    rw [hdiff, ContinuousLinearMap.zero_comp] at H'
    exact H'
  exact box_open.is_const_of_fderiv_eq_zero
    (((convex_Ioo (-1 : ℝ) 1).prod (convex_ball (0 : ℂ) 1)).isPreconnected)
    (fun _ hw => (hh hw).differentiableAt.differentiableWithinAt)
    (fun _ hw => (hh hw).fderiv) hq hp

/-- Every zero mode at an irreducible critical point has vanishing gauge scalar. -/
theorem kernel_scalar_zero [PreconnectedSpace M] {r : ℝ} (hr : 0 < r) {u : Configuration I M}
    (hu : Solves g h r u) (hirr : ∃ x, u.spinor x ≠ 0) {v : M → Variation}
    (hv : Eigen g r u 1 0 v) (x : M) : (v x).2.2 = 0 := by
  let z (y : M) := (v y).2.2
  have hz : ContMDiff I 𝓘(ℝ) ∞ z :=
    ((ContinuousLinearMap.snd ℝ Spinor ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ))).contDiff.contMDiff.comp hv.1
  have hw := congrFun (gauge_of_kernel_eq_zero g hu hv)
  have hd (y : M) (j : Fin 3) : g.frame.deriv j z y = 0 := by
    have := congrArg (fun w : Variation => w.1 j) (hw y)
    exact neg_eq_zero.mp this
  obtain ⟨y,hy⟩ := hirr
  have hs : scaledSpinor r u y ≠ 0 :=
    smul_ne_zero (Real.sqrt_pos.mpr (mul_pos (by norm_num) hr)).ne' hy
  have hs' : Complex.I • scaledSpinor r u y ≠ 0 := smul_ne_zero Complex.I_ne_zero hs
  have he : z y • (Complex.I • scaledSpinor r u y) = 0 := congrArg (fun w : Variation => w.2.1) (hw y)
  exact ((locallyConstant_of_frame_deriv_zero c g.frame hz hd).apply_eq_of_preconnectedSpace x y).trans
    ((smul_eq_zero.mp he).resolve_right hs')

end Submission.Obl.Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge
