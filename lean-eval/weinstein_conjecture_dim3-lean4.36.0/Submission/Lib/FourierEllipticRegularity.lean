-- Adapted from: here:o018
import Submission.Lib.FourierEllipticRegularity.LocalRepresentative

/-! # Fourier tests for a weak first-order elliptic system in a coordinate chart -/

noncomputable section
namespace Submission.Lib.FourierEllipticRegularity

open Set MeasureTheory Function Filter FourierTransform
open scoped ContDiff Topology RealInnerProductSpace SchwartzMap

abbrev CoordinateSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

local notation "X" => CoordinateSpace d
abbrev EndF (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] := F →L[ℂ] F

def axisDeriv (j : Fin d) (q : X → ℂ) (x : X) : ℂ :=
  fderiv ℝ q x (EuclideanSpace.single j 1)

def WeakSystem (A : Fin d → X → EndF F) (B : X → EndF F) (v : X → F) (U : Set X) : Prop :=
  ∀ (q : X → ℂ), ContDiff ℝ ∞ q → HasCompactSupport q → tsupport q ⊆ U →
    (∫ x, (∑ j, axisDeriv j q x • A j x (v x)) + q x • B x (v x)) = 0

omit [CompleteSpace F] in
private theorem integrable_schwartz_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {μ : Measure V} (a : 𝓢(V,EndF F)) {v : V → F} (hv : Integrable v μ) :
    Integrable (fun x ↦ a x (v x)) μ := by
  apply (hv.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 a)).mono'
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (a.continuous.aestronglyMeasurable.prodMk hv.aestronglyMeasurable))
  exact Eventually.of_forall fun x ↦ ((a x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (a.norm_le_seminorm ℝ _) (norm_nonneg _))

private theorem partial_smooth {q : X → ℂ} (hq : ContDiff ℝ ∞ q) (j : Fin d) :
    ContDiff ℝ ∞ (axisDeriv j q) := (hq.fderiv_right (by simp)).clm_apply contDiff_const

private theorem partial_support (q : X → ℂ) (j : Fin d) : tsupport (axisDeriv j q) ⊆ tsupport q :=
  (tsupport_comp_subset (g := fun a : X →L[ℝ] ℂ ↦ a (EuclideanSpace.single j 1)) rfl
    (fderiv ℝ q)).trans (tsupport_fderiv_subset ℝ)

private def testSource (A : Fin d → X → EndF F) (B : X → EndF F) (q : X → ℂ) (x : X) :=
  (∑ j, axisDeriv j q x • A j x) + q x • B x

omit [CompleteSpace F] in
private theorem testSource_smooth {A : Fin d → X → EndF F} {B : X → EndF F}
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (hB : ContDiff ℝ ∞ B) {q : X → ℂ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (testSource A B q) :=
  (ContDiff.sum (fun j _ ↦ (partial_smooth hq j).smul (hA j))).add (hq.smul hB)

omit [CompleteSpace F] in
private theorem testSource_support (A : Fin d → X → EndF F) (B : X → EndF F) (q : X → ℂ) :
    tsupport (testSource A B q) ⊆ tsupport q := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  contrapose hx
  have hz j := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (partial_support q j h))
  exact notMem_support.mpr (by simp [testSource, hz, image_eq_zero_of_notMem_tsupport hx])

private def phase (ξ x : X) := (Real.fourierChar (-⟪x, ξ⟫) : ℂ)
private def freqUnit : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem phase_smooth (ξ : X) : ContDiff ℝ ∞ (phase ξ) := by
  unfold phase
  simp only [Real.fourierChar_apply]
  apply (Complex.contDiff_exp (𝕜 := ℝ)).comp
  apply ContDiff.mul _ contDiff_const
  apply Complex.ofRealCLM.contDiff.comp
  exact contDiff_const.mul ((contDiff_id.inner ℝ contDiff_const).neg)

private theorem partial_phase (ξ x : X) (j : Fin d) :
    axisDeriv j (phase ξ) x = -(freqUnit * (ξ j : ℂ)) * phase ξ x := by
  have he := Real.fderiv_fourierChar_neg_bilinear_left_apply (innerSL ℝ (E := X))
    x (EuclideanSpace.single j 1) ξ
  change axisDeriv j (phase ξ) x = -2 * (Real.pi : ℂ) * Complex.I *
    (⟪EuclideanSpace.single j (1:ℝ), ξ⟫ : ℝ) * phase ξ x at he
  simpa [freqUnit, EuclideanSpace.inner_single_left, mul_assoc] using he

private theorem integrable_flux {A : X → EndF F} (hA : ContDiff ℝ ∞ A) {v : X → F} (hv : Integrable v)
    {q : X → ℂ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    Integrable (fun x ↦ A x (q x • v x)) := by
  let a : 𝓢(X,EndF F) := (hc.smul_right (f' := A)).toSchwartzMap (hq.smul hA)
  simpa only [map_smul] using! (integrable_schwartz_apply a hv)

private theorem fourier_equation {A : Fin d → X → EndF F} {B : X → EndF F} {v : X → F}
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (hB : ContDiff ℝ ∞ B) (hv : Integrable v)
    {U : Set X} (he : WeakSystem A B v U)
    {q : X → ℂ} (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) (hs : tsupport q ⊆ U) (ξ : X) :
    𝓕 (fun x ↦ testSource A B q x (v x)) ξ =
      freqUnit • ∑ j, (ξ j : ℂ) • 𝓕 (fun x ↦ A j x (q x • v x)) ξ := by
  let c := phase ξ
  have hprod := he (c * q) ((phase_smooth ξ).mul hq) hqc.mul_left
    ((tsupport_mul_subset_right (f := c) (g := q)).trans hs)
  have hder (j : Fin d) (x : X) :
      axisDeriv j (c*q) x = c x * axisDeriv j q x - (freqUnit * (ξ j : ℂ)) * (c x * q x) := by
    have h := fderiv_mul ((phase_smooth ξ).differentiable (by simp) x) (hq.differentiable (by simp) x)
    dsimp [axisDeriv] at *
    rw [h, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    rw [show fderiv ℝ c x (EuclideanSpace.single j 1) = _ from partial_phase ξ x j]
    dsimp [c]
    ring
  have hpt (x : X) :
      (∑ j, axisDeriv j (c*q) x • A j x (v x)) + (c*q) x • B x (v x) =
        c x • testSource A B q x (v x) - freqUnit • ∑ j, (ξ j : ℂ) • c x • A j x (q x • v x) := by
    simp only [hder, sub_smul, testSource, add_apply, sum_apply,
      smul_apply, smul_add, Finset.smul_sum, Pi.mul_apply, map_smul,
      Finset.sum_sub_distrib, smul_smul]
    have hx (j : Fin d) : freqUnit * ↑(ξ j) * (c x * q x) = freqUnit * (↑(ξ j) * (c x * q x)) := by ring
    simp only [hx]
    abel
  have ha : HasCompactSupport (testSource A B q) :=
    hqc.of_isClosed_subset isClosed_closure (testSource_support A B q)
  have hI : Integrable (fun x ↦ testSource A B q x (v x)) := integrable_schwartz_apply (ha.toSchwartzMap (testSource_smooth hA hB hq)) hv
  have hI' : Integrable (fun x ↦ c x • testSource A B q x (v x)) := by
    simpa only [c, phase, ← Circle.smul_def] using (Real.fourierIntegral_convergent_iff ξ).mpr hI
  have hJ j : Integrable (fun x ↦ c x • A j x (q x • v x)) := by
    simpa only [c, phase, ← Circle.smul_def] using
      (Real.fourierIntegral_convergent_iff ξ).mpr (integrable_flux (hA j) hv hq hqc)
  simp_rw [hpt] at hprod
  rw [integral_sub hI' ((integrable_finsetSum Finset.univ (fun j _ ↦ (hJ j).fun_smul (ξ j : ℂ))).fun_smul freqUnit),
    integral_smul, integral_finsetSum _ (fun j _ ↦ (hJ j).fun_smul (ξ j : ℂ)), sub_eq_zero] at hprod
  simpa only [Real.fourier_eq, Circle.smul_def, c, phase, integral_smul] using hprod

private theorem split_flux {A : X → EndF F} {w : X → F} (hw : Integrable w)
    (hA : Integrable (fun x ↦ A x (w x))) (p ξ : X) :
    A p (𝓕 w ξ) = 𝓕 (fun x ↦ A x (w x)) ξ - 𝓕 (fun x ↦ (A x - A p) (w x)) ξ := by
  have hw' := (Real.fourierIntegral_convergent_iff ξ).mpr hw
  have hA' := (Real.fourierIntegral_convergent_iff ξ).mpr hA
  simp only [Real.fourier_eq, sub_apply, smul_sub]
  rw [integral_sub hA']
  · simp only [← ContinuousLinearMap.map_smul_of_tower, (A p).integral_comp_comm hw',
      sub_sub_cancel]
  · simpa only [← ContinuousLinearMap.map_smul_of_tower] using! (A p).integrable_comp hw'

private theorem one_le_norm_freqUnit : 1 ≤ ‖freqUnit‖ := by
  simp only [freqUnit, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  linarith [Real.pi_gt_three]

/-- The injective frozen principal symbol turns the distributional equation into
the local Fourier estimate used in the cutoff induction. -/
theorem localSymbolEstimate_of_weakSystem {A : Fin d → X → EndF F} {B : X → EndF F} {v : X → F}
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (hB : ContDiff ℝ ∞ B) (hv : Integrable v)
    {U : Set X} (he : WeakSystem A B v U) {p : X} {C : ℝ} (hC : 0 ≤ C)
    (hell : ∀ (ξ : X) (z : F), ‖ξ‖ * ‖z‖ ≤ C * ‖∑ j, (ξ j : ℂ) • A j p z‖) :
    LocalSymbolEstimate A v U p C := by
  classical
  intro φ hs
  let q (x : X) : ℂ := φ x
  have hq : ContDiff ℝ ∞ q := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hsub : tsupport q ⊆ tsupport φ := tsupport_comp_subset Complex.ofReal_zero φ
  have hqc : HasCompactSupport q := φ.hasCompactSupport.of_isClosed_subset isClosed_closure hsub
  have ha : HasCompactSupport (testSource A B q) :=
    hqc.of_isClosed_subset isClosed_closure (testSource_support A B q)
  let a := ha.toSchwartzMap (testSource_smooth hA hB hq)
  refine ⟨a, (testSource_support A B q).trans hsub, ?_⟩
  intro ξ
  let w (x : X) := φ x • v x
  have hw : Integrable w := integrable_bump_smul hv φ
  let T (j : Fin d) := 𝓕 (fun x ↦ A j x (w x)) ξ
  let R (j : Fin d) := 𝓕 (fun x ↦ (A j x - A j p) (w x)) ξ
  have hspl (j : Fin d) : A j p (𝓕 w ξ) = T j - R j := by
    apply split_flux hw
    simpa only [q, Complex.coe_smul] using! integrable_flux (hA j) hv hq hqc
  have htest : 𝓕 (fun x ↦ a x (v x)) ξ = freqUnit • ∑ j, (ξ j : ℂ) • T j := by
    simpa only [q, Complex.coe_smul] using! fourier_equation hA hB hv he hq hqc (hsub.trans hs) ξ
  have hT : ‖∑ j, (ξ j : ℂ) • T j‖ ≤ ‖𝓕 (fun x ↦ a x (v x)) ξ‖ := by
    rw [htest, norm_smul]
    exact le_mul_of_one_le_left (norm_nonneg _) one_le_norm_freqUnit
  have hR : ‖∑ j, (ξ j : ℂ) • R j‖ ≤ ‖ξ‖ * ∑ j, ‖R j‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [norm_smul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le ξ j) (norm_nonneg _)
  apply (hell ξ (𝓕 w ξ)).trans
  apply mul_le_mul_of_nonneg_left _ hC
  simp_rw [hspl, smul_sub, Finset.sum_sub_distrib]
  exact (norm_sub_le _ _).trans (add_le_add hT hR)

theorem weakSystem_local_Ck {A : Fin d → X → EndF F} {B : X → EndF F} {v : X → F}
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (hB : ContDiff ℝ ∞ B) (hv : Integrable v)
    {U : Set X} (he : WeakSystem A B v U) {p : X} (hp : U ∈ 𝓝 p) {C : ℝ} (hC : 0 ≤ C)
    (hell : ∀ (ξ : X) (z : F), ‖ξ‖ * ‖z‖ ≤ C * ‖∑ j, (ξ j : ℂ) • A j p z‖) (k : ℕ) :
    ∃ f : X → F, ContDiff ℝ k f ∧ ∃ W ∈ 𝓝 p, IsOpen W ∧ v =ᵐ[volume.restrict W] f :=
  exists_local_Ck_rep hv (local_fourier_decay hA hv hp hC
    (localSymbolEstimate_of_weakSystem hA hB hv he hC hell)) k

end Submission.Lib.FourierEllipticRegularity
