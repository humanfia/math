import Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.NormalCoordinates
import Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.JetAlgebra

open Set Filter
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace

local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

def normalJacobian (Γ : E →L[ℝ] E →L[ℝ] E) (x : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - Γ x

@[simp] lemma normalJacobian_zero (Γ : E →L[ℝ] E →L[ℝ] E) (a : E) :
    normalJacobian Γ 0 a = a := by simp [normalJacobian]

lemma normalJacobian_hasFDerivAt (Γ : E →L[ℝ] E →L[ℝ] E) (x a : E) :
    HasFDerivAt (fun y => normalJacobian Γ y a) (-Γ.flip a) x := by
  convert (hasFDerivAt_const a x).sub (Γ.flip a).hasFDerivAt using 1
  · ext y
    simp [normalJacobian]
  · simp

lemma normalJacobian_contDiff (Γ : E →L[ℝ] E →L[ℝ] E) (a : E) :
    ContDiff ℝ ∞ (fun x => normalJacobian Γ x a) := by
  unfold normalJacobian
  fun_prop

/-- Each coefficient of the pullback metric in the quadratic coordinates. -/
def normalMetric (G : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E →L[ℝ] E →L[ℝ] E)
    (a b x : E) : ℝ :=
  G (normalCoordinateMap Γ x) (normalJacobian Γ x a) (normalJacobian Γ x b)

@[simp] lemma normalMetric_zero (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E →L[ℝ] E →L[ℝ] E) (a b : E) : normalMetric G Γ a b 0 = G 0 a b := by
  simp [normalMetric, normalCoordinateMap_zero]

lemma normalMetric_contDiffAt {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ContDiffAt ℝ 2 G 0) (Γ : E →L[ℝ] E →L[ℝ] E) (a b : E) :
    ContDiffAt ℝ 2 (normalMetric G Γ a b) 0 := by
  have hg : ContDiffAt ℝ 2 G (normalCoordinateMap Γ 0) := by
    simpa only [normalCoordinateMap_zero] using hG
  exact ((hg.comp 0 ((normalCoordinateMap_contDiff Γ).of_le (by simp)).contDiffAt).clm_apply
    (((normalJacobian_contDiff Γ a).of_le (by simp)).contDiffAt)).clm_apply
      (((normalJacobian_contDiff Γ b).of_le (by simp)).contDiffAt)

lemma normalMetric_fderiv
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E →L[ℝ] E →L[ℝ] E}
    (hΓ : ∀ a b, Γ a b = Γ b a) {x : E}
    (hG : DifferentiableAt ℝ G (normalCoordinateMap Γ x)) (a b h : E) :
    fderiv ℝ (normalMetric G Γ a b) x h =
      fderiv ℝ G (normalCoordinateMap Γ x) (normalJacobian Γ x h)
        (normalJacobian Γ x a) (normalJacobian Γ x b)
      - G (normalCoordinateMap Γ x) (Γ h a) (normalJacobian Γ x b)
      - G (normalCoordinateMap Γ x) (normalJacobian Γ x a) (Γ h b) := by
  have hh := ((hG.hasFDerivAt.comp x (normalCoordinateMap_hasFDerivAt Γ hΓ x)).clm_apply
    (normalJacobian_hasFDerivAt Γ x a)).clm_apply (normalJacobian_hasFDerivAt Γ x b)
  have he := congrArg (fun L : E →L[ℝ] ℝ => L h) hh.fderiv
  dsimp only [Function.comp_def] at he
  change fderiv ℝ (normalMetric G Γ a b) x h = _ at he
  rw [he]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    neg_apply, map_neg]
  change -G (normalCoordinateMap Γ x) (normalJacobian Γ x a) (Γ h b) +
    (-G (normalCoordinateMap Γ x) (Γ h a) (normalJacobian Γ x b) +
      fderiv ℝ G (normalCoordinateMap Γ x) (normalJacobian Γ x h)
        (normalJacobian Γ x a) (normalJacobian Γ x b)) = _
  ring

lemma normalMetric_fderiv_zero {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Γ : E →L[ℝ] E →L[ℝ] E} (hG : DifferentiableAt ℝ G 0)
    (hΓ : ∀ a b, Γ a b = Γ b a)
    (hcompat : ∀ v a b, fderiv ℝ G 0 v a b = G 0 (Γ v a) b + G 0 a (Γ v b))
    (a b : E) : fderiv ℝ (normalMetric G Γ a b) 0 = 0 := by
  ext h
  have hg : DifferentiableAt ℝ G (normalCoordinateMap Γ 0) := by
    simpa only [normalCoordinateMap_zero] using hG
  simp only [normalMetric_fderiv hΓ hg, normalCoordinateMap_zero, normalJacobian_zero,
    hcompat, zero_apply]
  ring

/-- The actual second derivative of the corrected metric is its explicit jet. -/
theorem normalMetric_second_fderiv
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E →L[ℝ] E →L[ℝ] E}
    (hG : ContDiffAt ℝ 2 G 0) (hΓ : ∀ a b, Γ a b = Γ b a) (h k a b : E) :
    fderiv ℝ (fun x => fderiv ℝ (normalMetric G Γ a b) x k) 0 h =
      normalMetricJet (G 0) (fderiv ℝ G 0) (fderiv ℝ (fderiv ℝ G) 0) Γ h k a b := by
  have hGc : HasFDerivAt (fun x => G (normalCoordinateMap Γ x)) (fderiv ℝ G 0) 0 := by
    have hd : HasFDerivAt G (fderiv ℝ G 0) (normalCoordinateMap Γ 0) := by
      simpa only [normalCoordinateMap_zero] using
        (hG.differentiableAt (by norm_num)).hasFDerivAt
    have hc := hd.comp 0 (normalCoordinateMap_hasFDerivAt_zero Γ)
    simpa only [Function.comp_def, normalCoordinateMap_zero, ContinuousLinearMap.comp_id] using! hc
  have hDG : ContDiffAt ℝ 1 (fderiv ℝ G) 0 := hG.fderiv_right (by norm_num)
  have hDc : HasFDerivAt (fun x => fderiv ℝ G (normalCoordinateMap Γ x))
      (fderiv ℝ (fderiv ℝ G) 0) 0 := by
    have hd : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) 0)
        (normalCoordinateMap Γ 0) := by
      simpa only [normalCoordinateMap_zero] using
        (hDG.differentiableAt (by norm_num)).hasFDerivAt
    have hc := hd.comp 0 (normalCoordinateMap_hasFDerivAt_zero Γ)
    simpa only [Function.comp_def, normalCoordinateMap_zero, ContinuousLinearMap.comp_id] using! hc
  have ht := (((hDc.clm_apply (normalJacobian_hasFDerivAt Γ 0 k)).clm_apply
    (normalJacobian_hasFDerivAt Γ 0 a)).clm_apply (normalJacobian_hasFDerivAt Γ 0 b))
      |>.sub ((hGc.clm_apply (hasFDerivAt_const (Γ k a) (0 : E))).clm_apply
        (normalJacobian_hasFDerivAt Γ 0 b))
      |>.sub ((hGc.clm_apply (normalJacobian_hasFDerivAt Γ 0 a)).clm_apply
        (hasFDerivAt_const (Γ k b) (0 : E)))
  have heq : (fun x => fderiv ℝ (normalMetric G Γ a b) x k) =ᶠ[𝓝 0]
      (fun x => fderiv ℝ G (normalCoordinateMap Γ x) (normalJacobian Γ x k)
          (normalJacobian Γ x a) (normalJacobian Γ x b)
        - G (normalCoordinateMap Γ x) (Γ k a) (normalJacobian Γ x b)
        - G (normalCoordinateMap Γ x) (normalJacobian Γ x a) (Γ k b)) := by
    have hc : Tendsto (normalCoordinateMap Γ) (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt, normalCoordinateMap_zero] using
        (normalCoordinateMap_contDiff Γ).continuous.continuousAt (x := (0 : E))
    filter_upwards [hc.eventually (hG.eventually (by norm_num))] with x hx
    exact normalMetric_fderiv hΓ (hx.differentiableAt (by norm_num)) a b k
  simp only [Pi.sub_def] at ht
  rw [heq.fderiv_eq, ht.fderiv]
  simp only [normalMetricJet, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, neg_apply, zero_apply, map_neg, map_zero,
    normalCoordinateMap_zero, normalJacobian_zero]
  ring

lemma fderiv_connection_symmetric {C : E → E →L[ℝ] E →L[ℝ] E}
    (hC : DifferentiableAt ℝ C 0)
    (hsym : ∀ᶠ x in 𝓝 (0 : E), ∀ a b, C x a b = C x b a) (h a b : E) :
    fderiv ℝ C 0 h a b = fderiv ℝ C 0 h b a := by
  have hab := (hC.hasFDerivAt.clm_apply (hasFDerivAt_const a (0 : E))).clm_apply
    (hasFDerivAt_const b (0 : E))
  have hba := (hC.hasFDerivAt.clm_apply (hasFDerivAt_const b (0 : E))).clm_apply
    (hasFDerivAt_const a (0 : E))
  have heq := hab.unique (hba.congr_of_eventuallyEq (hsym.mono fun x hx => hx a b))
  simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add, add_zero] using
      congrArg (fun L : E →L[ℝ] E => L h) heq

/-- Differentiate metric compatibility in coordinates. -/
lemma metric_compatibility_second
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {C : E → E →L[ℝ] E →L[ℝ] E}
    (hG : ContDiffAt ℝ 2 G 0) (hC : DifferentiableAt ℝ C 0)
    (hcompat : ∀ᶠ x in 𝓝 (0 : E), ∀ k a b,
      fderiv ℝ G x k a b = G x (C x k a) b + G x a (C x k b)) (h k a b : E) :
    fderiv ℝ (fderiv ℝ G) 0 h k a b =
      fderiv ℝ G 0 h (C 0 k a) b + G 0 (fderiv ℝ C 0 h k a) b +
        fderiv ℝ G 0 h a (C 0 k b) + G 0 a (fderiv ℝ C 0 h k b) := by
  have hdG := (hG.differentiableAt (by norm_num)).hasFDerivAt
  have hdDG := ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hl := ((hdDG.clm_apply (hasFDerivAt_const k (0 : E))).clm_apply
    (hasFDerivAt_const a (0 : E))).clm_apply (hasFDerivAt_const b (0 : E))
  have hdC (v : E) := (hC.hasFDerivAt.clm_apply (hasFDerivAt_const k (0 : E))).clm_apply
    (hasFDerivAt_const v (0 : E))
  have hr := ((hdG.clm_apply (hdC a)).clm_apply (hasFDerivAt_const b (0 : E))).add
    ((hdG.clm_apply (hasFDerivAt_const a (0 : E))).clm_apply (hdC b))
  have he : (fun x => fderiv ℝ G x k a b) =ᶠ[𝓝 0]
      (fun x => G x (C x k a) b + G x a (C x k b)) :=
    hcompat.mono fun x hx => hx k a b
  have heq := hl.unique (hr.congr_of_eventuallyEq he)
  have hh := congrArg (fun L : E →L[ℝ] ℝ => L h) heq
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add] at hh
  linarith

/-- The curvature of a compatible torsion-free coordinate connection is
exactly the curvature combination of the corrected metric's second jet. -/
theorem normalMetric_curvature
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {C : E → E →L[ℝ] E →L[ℝ] E}
    (hG : ContDiffAt ℝ 2 G 0) (hC : DifferentiableAt ℝ C 0)
    (hGsym : ∀ a b, G 0 a b = G 0 b a)
    (hCsym : ∀ᶠ x in 𝓝 (0 : E), ∀ a b, C x a b = C x b a)
    (hcompat : ∀ᶠ x in 𝓝 (0 : E), ∀ k a b,
      fderiv ℝ G x k a b = G x (C x k a) b + G x a (C x k b)) (a b : E) :
    fderiv ℝ (fun x => fderiv ℝ (normalMetric G (C 0) a b) x b) 0 a -
        (fderiv ℝ (fun x => fderiv ℝ (normalMetric G (C 0) b b) x a) 0 a +
          fderiv ℝ (fun x => fderiv ℝ (normalMetric G (C 0) a a) x b) 0 b) / 2 =
      G 0 (fderiv ℝ C 0 a b b - fderiv ℝ C 0 b a b +
        C 0 a (C 0 b b) - C 0 b (C 0 a b)) a := by
  have hc := hCsym.self_of_nhds
  have hm := hcompat.self_of_nhds
  simp only [normalMetric_second_fderiv hG hc]
  rw [normalMetricJet_curvature _ _ _ _ hGsym hc hm]
  exact (curvature_eq_metric_second_jet _ _ _ _ _ hGsym hc
    (fderiv_connection_symmetric hC hCsym) hm (metric_compatibility_second hG hC hcompat)
    a b).symm

end Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound
