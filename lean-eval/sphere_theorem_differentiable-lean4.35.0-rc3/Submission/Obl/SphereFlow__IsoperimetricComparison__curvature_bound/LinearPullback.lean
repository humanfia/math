import Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.MetricJet
import Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.PlanarMetric

open Set Filter
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance pullbackNormedGroupBilinearE : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance pullbackNormedSpaceBilinearE : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
local instance pullbackNormedGroupBilinear : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance pullbackNormedSpaceBilinear : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance pullbackNormedGroupTrilinear : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance pullbackNormedSpaceTrilinear : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

def frameLinear (a b : E) : (ℝ × ℝ) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b

lemma frameLinear_apply (a b : E) (p : ℝ × ℝ) : frameLinear a b p = p.1 • a + p.2 • b := rfl
@[simp] lemma frameLinear_e₁ (a b : E) : frameLinear a b e₁ = a := by simp [frameLinear_apply, e₁]
@[simp] lemma frameLinear_e₂ (a b : E) : frameLinear a b e₂ = b := by simp [frameLinear_apply, e₂]

lemma contDiffAt_comp_linear_zero {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (L : P →L[ℝ] E) :
    ContDiffAt ℝ 2 (fun p => f (L p)) 0 := by
  apply ContDiffAt.comp 0 _ L.contDiff.contDiffAt
  simpa only [map_zero] using hf

lemma fderiv_comp_linear {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : E → ℝ} (L : P →L[ℝ] E) {p : P} (hf : DifferentiableAt ℝ f (L p)) :
    fderiv ℝ (fun q => f (L q)) p = (fderiv ℝ f (L p)).comp L :=
  (hf.hasFDerivAt.comp p L.hasFDerivAt).fderiv

lemma fderiv_comp_linear_zero {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : E → ℝ} (hf : DifferentiableAt ℝ f 0) (hzero : fderiv ℝ f 0 = 0) (L : P →L[ℝ] E) :
    fderiv ℝ (fun p => f (L p)) 0 = 0 := by
  rw [fderiv_comp_linear L (by simpa only [map_zero] using hf), map_zero, hzero,
    ContinuousLinearMap.zero_comp]

lemma second_fderiv_comp_linear {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (L : P →L[ℝ] E) (v w : P) :
    fderiv ℝ (fderiv ℝ (fun p => f (L p))) 0 v w =
      fderiv ℝ (fun y => fderiv ℝ f y (L w)) 0 (L v) := by
  have hcomp := contDiffAt_comp_linear_zero hf L
  have hdcomp := (hcomp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heval := hdcomp.hasFDerivAt.clm_apply (hasFDerivAt_const w (0 : P))
  have hv := congrArg (fun A : P →L[ℝ] ℝ => A v) heval.fderiv
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add, add_zero] at hv
  rw [← hv]
  have he : (fun p => fderiv ℝ (fun q => f (L q)) p w) =ᶠ[𝓝 (0 : P)]
      (fun p => fderiv ℝ f (L p) (L w)) := by
    have ht : Tendsto L (𝓝 (0 : P)) (𝓝 (0 : E)) := by
      simpa only [ContinuousAt, map_zero] using L.continuous.continuousAt (x := (0 : P))
    filter_upwards [ht.eventually (hf.eventually (by norm_num))] with p hp
    rw [fderiv_comp_linear L (hp.differentiableAt (by norm_num))]
    rfl
  rw [he.fderiv_eq]
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ f y (L w)) 0 :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (L w))
  rw [fderiv_comp_linear (f := fun y => fderiv ℝ f y (L w)) L
    (by simpa only [map_zero] using hd), map_zero]
  rfl

def normalPlanarMetric
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E →L[ℝ] E →L[ℝ] E}
    (hG : ContDiffAt ℝ 2 G 0) (hΓ : ∀ a b, Γ a b = Γ b a)
    (hm : ∀ v a b, fderiv ℝ G 0 v a b = G 0 (Γ v a) b + G 0 a (Γ v b))
    (a b : E) (h₁₁ : G 0 a a = 1) (h₁₂ : G 0 a b = 0) (h₂₂ : G 0 b b = 1) :
    PlanarMetricJet where
  g₁₁ p := normalMetric G Γ a a (frameLinear a b p)
  g₁₂ p := normalMetric G Γ a b (frameLinear a b p)
  g₂₂ p := normalMetric G Γ b b (frameLinear a b p)
  smooth₁₁ := contDiffAt_comp_linear_zero (normalMetric_contDiffAt hG Γ a a) _
  smooth₁₂ := contDiffAt_comp_linear_zero (normalMetric_contDiffAt hG Γ a b) _
  smooth₂₂ := contDiffAt_comp_linear_zero (normalMetric_contDiffAt hG Γ b b) _
  value₁₁ := by simpa only [map_zero, normalMetric_zero] using h₁₁
  value₁₂ := by simpa only [map_zero, normalMetric_zero] using h₁₂
  value₂₂ := by simpa only [map_zero, normalMetric_zero] using h₂₂
  first₁₁ := fderiv_comp_linear_zero
    ((normalMetric_contDiffAt hG Γ a a).differentiableAt (by norm_num))
    (normalMetric_fderiv_zero (hG.differentiableAt (by norm_num)) hΓ hm a a) _
  first₁₂ := fderiv_comp_linear_zero
    ((normalMetric_contDiffAt hG Γ a b).differentiableAt (by norm_num))
    (normalMetric_fderiv_zero (hG.differentiableAt (by norm_num)) hΓ hm a b) _
  first₂₂ := fderiv_comp_linear_zero
    ((normalMetric_contDiffAt hG Γ b b).differentiableAt (by norm_num))
    (normalMetric_fderiv_zero (hG.differentiableAt (by norm_num)) hΓ hm b b) _

theorem normalPlanarMetric_curvature
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {C : E → E →L[ℝ] E →L[ℝ] E}
    (hG : ContDiffAt ℝ 2 G 0) (hC : DifferentiableAt ℝ C 0)
    (hGsym : ∀ a b, G 0 a b = G 0 b a)
    (hCsym : ∀ᶠ x in 𝓝 (0 : E), ∀ a b, C x a b = C x b a)
    (hm : ∀ᶠ x in 𝓝 (0 : E), ∀ v a b,
      fderiv ℝ G x v a b = G x (C x v a) b + G x a (C x v b))
    (a b : E) (h₁₁ : G 0 a a = 1) (h₁₂ : G 0 a b = 0) (h₂₂ : G 0 b b = 1) :
    (normalPlanarMetric hG hCsym.self_of_nhds hm.self_of_nhds a b h₁₁ h₁₂ h₂₂).curvature =
      G 0 (fderiv ℝ C 0 a b b - fderiv ℝ C 0 b a b +
        C 0 a (C 0 b b) - C 0 b (C 0 a b)) a := by
  unfold PlanarMetricJet.curvature PlanarMetricJet.second₁₁ PlanarMetricJet.second₁₂
    PlanarMetricJet.second₂₂ normalPlanarMetric
  simp only [second_fderiv_comp_linear (normalMetric_contDiffAt hG (C 0) a a),
    second_fderiv_comp_linear (normalMetric_contDiffAt hG (C 0) a b),
    second_fderiv_comp_linear (normalMetric_contDiffAt hG (C 0) b b),
    frameLinear_e₁, frameLinear_e₂]
  rw [add_comm]
  exact normalMetric_curvature hG hC hGsym hCsym hm a b

end Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound
