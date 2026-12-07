import Submission.Obl.Configuration__existsClutchingPropagator.Average

/-!
# Contracting a three-form in four translation coordinates

For fixed displacement `a`, the sample point has translation coordinate
`(m + l a) / k`. We average these pullbacks. When `l = 1`, changing the
integration variable to the sample point contributes a Jacobian `k^4`.
The three tangent slots consume three powers of `k`, so the average
extends smoothly by zero when the scale reaches zero.
-/

namespace Submission.Obl.Configuration__existsClutchingPropagator

open Submission.Lib.TetrahedronIntegral MeasureTheory Metric Set Filter Topology
open scoped ContDiff

noncomputable section

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def sample (l k : Q × E → ℝ) (a : E) (z : Q × E) : Q × E :=
  (z.1, (k z)⁻¹ • (z.2 + l z • a))

def transport (l k : Q × E → ℝ) (η : ThreeForm (Q × E)) (z : Q × E) :=
  if k z = 0 then 0 else average (fun a ↦ pull (sample l k a) η) z

theorem smoothAt_sample {l k : Q × E → ℝ} {z : Q × E}
    (hl : ContDiffAt ℝ ∞ l z) (hk : ContDiffAt ℝ ∞ k z) (hn : k z ≠ 0) (a : E) :
    ContDiffAt ℝ ∞ (fun w : (Q × E) × E ↦ sample l k w.2 w.1) (z,a) := by
  have hki : ContDiffAt ℝ ∞ (fun w : (Q × E) × E ↦ (k w.1)⁻¹) (z,a) :=
    (hk.comp (z,a) contDiffAt_fst).inv hn
  have hl' : ContDiffAt ℝ ∞ (fun w : (Q × E) × E ↦ l w.1) (z,a) := hl.comp (z,a) contDiffAt_fst
  exact (contDiffAt_fst.comp _ contDiffAt_fst).prodMk (hki.smul
    ((contDiffAt_snd.comp _ contDiffAt_fst).add (hl'.smul contDiffAt_snd)))

private theorem transport_regular_near {l k : Q × E → ℝ} {z : Q × E}
    (hk : ContinuousAt k z) (hn : k z ≠ 0) (η : ThreeForm (Q × E)) :
    transport l k η =ᶠ[𝓝 z] average (fun a ↦ pull (sample l k a) η) := by
  filter_upwards [hk.eventually_ne hn] with y hy
  exact ite_eq_right hy

theorem transport_identity {l k : Q × E → ℝ} {z : Q × E} (hl : l =ᶠ[𝓝 z] fun _ ↦ 0)
    (hk : k =ᶠ[𝓝 z] fun _ ↦ 1) (η : ThreeForm (Q × E)) : transport l k η z = η z := by
  rw [transport, ite_eq_right (by rw [hk.self_of_nhds]; exact one_ne_zero)]
  apply average_at_const
  intro a
  have he : sample l k a =ᶠ[𝓝 z] id := by
    filter_upwards [hl,hk] with y hy hy'
    simp [sample,hy,hy']
  change (η (sample l k a z)).compContinuousLinearMap _ = _
  rw [he.self_of_nhds, he.fderiv_eq, fderiv_id]
  rfl

private def tangent (k : Q × E → ℝ) (z : Q × E) (b : E) : Q × E →L[ℝ] Q × E :=
  (k z • ContinuousLinearMap.fst ℝ Q E).prod
    (ContinuousLinearMap.snd ℝ Q E - (fderiv ℝ k z).smulRight b)

private theorem scale_sample_deriv {l k : Q × E → ℝ} {z : Q × E} (a : E)
    (hl : l =ᶠ[𝓝 z] fun _ ↦ 1) (hk : ContDiffAt ℝ ∞ k z) (hn : k z ≠ 0) :
    k z • fderiv ℝ (sample l k a) z = tangent k z (sample l k a z).2 := by
  let b (y : Q × E) := (sample l k a y).2
  have hl' : ContDiffAt ℝ ∞ l z := (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq hl
  have hs : ContDiffAt ℝ ∞ (sample l k a) z :=
    (smoothAt_sample (z := z) hl' hk hn a).comp z (contDiffAt_id.prodMk contDiffAt_const)
  have hb : DifferentiableAt ℝ b z := hs.snd.differentiableAt (by simp)
  have he : (fun y ↦ k y • b y) =ᶠ[𝓝 z] fun y ↦ y.2 + a := by
    filter_upwards [hk.continuousAt.eventually_ne hn,hl] with y hy hy'
    simp [b,sample,hy',smul_smul,hy]
  have hD := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_smul (hk.differentiableAt (by simp)) hb,
    (hasFDerivAt_snd.add_const a).fderiv] at hD
  have hfull : fderiv ℝ (sample l k a) z =
      (ContinuousLinearMap.fst ℝ Q E).prod (fderiv ℝ b z) :=
    ((hasFDerivAt_fst (p := z)).prodMk hb.hasFDerivAt).fderiv
  rw [hfull]
  apply ContinuousLinearMap.ext
  intro v
  exact Prod.ext rfl (eq_sub_of_add_eq (DFunLike.congr_fun hD v))

private def regularPart (k : Q × E → ℝ) (η : ThreeForm (Q × E)) (z : Q × E) (b : E) :=
  kernel (k z • b - z.2) • (η (z.1,b)).compContinuousLinearMap (tangent k z b)

private theorem affine_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) {c : ℝ} (hc : c ≠ 0) (m : E) :
    (∫ a, g a) = c^4 • ∫ b, g (c • b - m) := by
  let h := fun b : E ↦ g (c • b - m)
  calc
    _ = ∫ a, g (a + (-m)) := (integral_add_right_eq_self g (-m)).symm
    _ = ∫ a, h (c⁻¹ • a) := by simp [h, smul_smul,hc,sub_eq_add_neg]
    _ = _ := by
      rw [Measure.integral_comp_inv_smul]
      simp [h,abs_of_nonneg (show 0 ≤ c^4 by positivity)]

private theorem transport_regular {l k : Q × E → ℝ} {z : Q × E}
    (hl : l =ᶠ[𝓝 z] fun _ ↦ 1) (hk : ContDiffAt ℝ ∞ k z)
    (η : ThreeForm (Q × E)) :
    transport l k η z = k z • ∫ b, regularPart k η z b := by
  by_cases hn : k z = 0
  · simp [transport,hn]
  rw [transport,ite_eq_right hn,average_eq_integral,affine_integral _ hn z.2,← integral_smul,
    ← integral_smul]
  apply integral_congr_ae
  filter_upwards with b
  let a := k z • b - z.2
  have hs : sample l k a z = (z.1,b) := by
    simp [sample,a,hl.self_of_nhds,add_sub_cancel,smul_smul,hn]
  have hD := scale_sample_deriv a hl hk hn
  rw [hs] at hD
  ext vs
  change (k z)^4 • (kernel a • η (sample l k a z) (fun i ↦ fderiv ℝ (sample l k a) z (vs i))) =
    k z • (kernel a • η (z.1,b) (fun i ↦ tangent k z b (vs i)))
  rw [hs, ← hD]
  simp only [smul_apply,
    (η (z.1,b)).map_smul_univ (fun _ ↦ k z), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  ring

private theorem smooth_regularIntegral {k : Q × E → ℝ} {η : ThreeForm (Q × E)}
    {z : Q × E} (hk : ContDiff ℝ ∞ k) (hs : ∀ b : E, ContDiffAt ℝ ∞ η (z.1,b))
    {R : ℝ} (hR : ∀ (w : Q) (b : E), R < ‖b‖ → η (w,b) = 0) :
    ContDiffAt ℝ ∞ (fun y ↦ ∫ b, regularPart k η y b) z := by
  have he (y : Q × E) : (∫ b in closedBall (0 : E) R, regularPart k η y b) =
      ∫ b, regularPart k η y b := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro b hb
    simp only [regularPart,hR _ _ (by simpa using hb)]
    ext v
    exact mul_zero _
  simp_rw [← he]
  apply smoothAt_ballIntegral (f := fun w ↦ regularPart k η w.1 w.2)
  intro b _
  have ht : ContDiff ℝ ∞ (fun w : (Q × E) × E ↦ tangent k w.1 w.2) := by
    let g (w : (Q × E) × E) := (k w.1 • ContinuousLinearMap.fst ℝ Q E,
      ContinuousLinearMap.snd ℝ Q E - (fderiv ℝ k w.1).smulRight w.2)
    change ContDiff ℝ ∞ ((ContinuousLinearMap.prodL (𝕜 := ℝ) ℝ (E := Q × E) (F := Q) (G := E)) ∘ g)
    apply (ContinuousLinearMap.prodL (𝕜 := ℝ) ℝ (E := Q × E) (F := Q) (G := E)).contDiff.comp
    apply ContDiff.prodMk ((hk.comp contDiff_fst).smul contDiff_const)
    apply ContDiff.sub contDiff_const
    exact ((ContinuousLinearMap.smulRightL ℝ (Q × E) E).contDiff.comp
      ((hk.fderiv_right (m := ∞) (by simp)).comp contDiff_fst)).clm_apply contDiff_snd
  exact ((smooth_kernel.comp (((hk.comp contDiff_fst).smul contDiff_snd).sub
    (contDiff_snd.comp contDiff_fst))).contDiffAt).smul
    (smooth_compForm ((hs b).comp (z,b) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd))
      ht.contDiffAt)

private theorem near_regularIntegral {l k : Q × E → ℝ} {z : Q × E} (η : ThreeForm (Q × E))
    (hl : l =ᶠ[𝓝 z] fun _ ↦ 1) (hk : ContDiff ℝ ∞ k) :
    transport l k η =ᶠ[𝓝 z] fun y ↦ k y • ∫ b, regularPart k η y b := by
  filter_upwards [hl.eventually_nhds] with y hy
  exact transport_regular hy hk.contDiffAt η

theorem transport_smooth_closed {l k : Q × E → ℝ} {η : ThreeForm (Q × E)} {z : Q × E}
    (hl : ContDiff ℝ ∞ l) (hk : ContDiff ℝ ∞ k) (hn : ∀ y, 0 ≤ k y)
    (hflat : k z = 0 → l =ᶠ[𝓝 z] fun _ ↦ 1)
    (hs : ∀ b : E, ContDiffAt ℝ ∞ η (z.1,b)) (hd : ∀ b : E, extDeriv η (z.1,b) = 0)
    {R : ℝ} (hR : ∀ (w : Q) (b : E), R < ‖b‖ → η (w,b) = 0) :
    ContDiffAt ℝ ∞ (transport l k η) z ∧ extDeriv (transport l k η) z = 0 := by
  by_cases hz : k z = 0
  · have he := near_regularIntegral η (hflat hz) hk
    have hI := smooth_regularIntegral hk hs hR
    refine ⟨(hk.contDiffAt.smul hI).congr_of_eventuallyEq he, ?_⟩
    have hmin : IsLocalMin k z := Eventually.of_forall (fun y ↦ hz ▸ hn y)
    rw [he.extDeriv_eq,extDeriv,fderiv_fun_smul (hk.differentiable (by simp) z)
      (hI.differentiableAt (by simp)),hz,hmin.fderiv_eq_zero]
    simp [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  · let f (w : (Q × E) × E) := sample l k w.2 w.1
    have hf (a : E) : ContDiffAt ℝ ∞ f (z,a) := smoothAt_sample hl.contDiffAt hk.contDiffAt hz a
    have he := transport_regular_near (l := l) hk.continuous.continuousAt hz η
    exact ⟨(smoothAt_averagePull (f := f) hf (fun a ↦ hs _)).congr_of_eventuallyEq he,
      he.extDeriv_eq.trans (closed_averagePull (f := f) hf (fun a ↦ hs _) (fun a ↦ hd _))⟩

/-- A pullback vanishes on a trace if all its translated samples do. -/
theorem pull_transport_zero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : Y → Q × E} {x : Y} {l k : Q × E → ℝ} {η : ThreeForm (Q × E)}
    (hl : ContDiff ℝ ∞ l) (hk : ContDiff ℝ ∞ k)
    (hs : ∀ b : E, ContDiffAt ℝ ∞ η ((g x).1,b))
    (hzero : ∀ a : E, k (g x) ≠ 0 → pull g (pull (sample l k a) η) x = 0) :
    pull g (transport l k η) x = 0 := by
  let L := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 3) (F := ℝ) (fderiv ℝ g x)
  change L (transport l k η (g x)) = 0
  by_cases hn : k (g x) = 0
  · simp [transport,hn]
  rw [transport,ite_eq_right hn]
  change L (∫ a in closedBall (0 : E) 2, kernel a • pull (sample l k a) η (g x)) = 0
  refine (L.integral_comp_comm (𝕜 := ℝ) (Fₗ := Y [⋀^Fin 3]→L[ℝ] ℝ)
    (φ := fun a ↦ kernel a • pull (sample l k a) η (g x))
    (μ := volume.restrict (closedBall 0 2)) ?_).symm.trans ?_
  · apply ContinuousOn.integrableOn_compact (isCompact_closedBall ..)
    intro a _
    have h := smoothAt_partialPull (f := fun z : (Q × E) × E ↦ sample l k z.2 z.1)
      (smoothAt_sample hl.contDiffAt hk.contDiffAt hn a) (hs _)
    exact (smooth_kernel.continuous.continuousAt.smul
      (h.continuousAt.comp (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt
  · apply setIntegral_eq_zero_of_forall_eq_zero
    intro a _
    rw [map_smul,show L (pull (sample l k a) η (g x)) = 0 from hzero a hn,smul_zero]

theorem transport_zero_far {l k : Q × E → ℝ} {η : ThreeForm (Q × E)} {z : Q × E}
    (hl : |l z| ≤ 1) (hk : |k z| ≤ 1) {R : ℝ}
    (hs : ∀ b : E, R < ‖b‖ → η (z.1,b) = 0) (hm : R + 2 < ‖z.2‖) :
    transport l k η z = 0 := by
  by_cases hn : k z = 0
  · simp [transport,hn]
  rw [transport,ite_eq_right hn]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro a ha
  have ha' : ‖a‖ ≤ 2 := by simpa using ha
  have hla : ‖l z • a‖ ≤ 2 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hl ha' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have he : ‖z.2‖ ≤ ‖z.2 + l z • a‖ + ‖l z • a‖ := by simpa using norm_sub_le (z.2+l z • a) (l z • a)
  have hval : k z • (sample l k a z).2 = z.2 + l z • a := by simp [sample,smul_smul,hn]
  have hnorm : ‖z.2 + l z • a‖ ≤ ‖(sample l k a z).2‖ := by
    calc
      _ = |k z| * ‖(sample l k a z).2‖ := by conv_lhs => rw [← hval,norm_smul,Real.norm_eq_abs]
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hk
  have h0 : η (sample l k a z) = 0 := hs (sample l k a z).2 (by linarith)
  change kernel a • (η (sample l k a z)).compContinuousLinearMap _ = 0
  rw [h0]
  ext v
  exact mul_zero _

end
end Submission.Obl.Configuration__existsClutchingPropagator
