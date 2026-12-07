import Submission.Lib.TetrahedronTorus
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayExtension

/- Adapted from this LOT tree, o003, x0014 at dbe9e41, CutCap.lean. -/

/-!
# The two-point form over a cap on the cutting circle

A smooth filling of the frame on the cutting circle determines a closed cap
form. For short chords its direction uses the frame at the midpoint. As the
chord grows, the frame moves backwards through the filling to the identity.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutCap

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronTorus
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Submission.Obl.Configuration__existsClutchingPropagator (joinBump)
open scoped ContDiff Manifold

noncomputable section

/-- A filling of the marked frame on the cutting circle, before flattening
its radial coordinate near the center and rim. -/
structure Filling (T : CutTorus) where
  frame : Base × E → E →L[ℝ] E
  smooth : ContDiff ℝ ∞ frame
  periodic : ∀ s x, Function.Periodic (fun t ↦ frame ((s,t),x)) 1
  bijective : ∀ q ∈ square, ∀ x, Function.Bijective (frame (q,x))
  collar : ∃ c < (1 : ℝ), ∀ q ∈ square, ∀ x : E, c < ‖x‖ →
    frame (q,x) = ContinuousLinearMap.id ℝ E
  center : ∀ t x, frame ((0,t),x) = ContinuousLinearMap.id ℝ E
  rim : ∀ t x, frame ((1,t),x) = T.frame ((0,t),x)

variable {T : CutTorus}

def delay (s : ℝ) : ℝ := Real.smoothTransition (3*s-1)

theorem smooth_delay : ContDiff ℝ ∞ delay :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem delay_mem (s : ℝ) : delay s ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem delay_center {s : ℝ} (hs : s ≤ 1/3) : delay s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem delay_rim {s : ℝ} (hs : 2/3 ≤ s) : delay s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

def parameter (z : PolarChart) : Base := (delay z.1.1 * RayExtension.weight z,z.1.2)

def centerPoint (z : PolarChart) : E :=
  midpoint ℝ z.2.1 (z.2.1 + FamilyInterpolation.chord z)

def vector (H : Filling T) (z : PolarChart) : E := H.frame (parameter z,centerPoint z) z.2.2.2

theorem smooth_parameter : ContDiff ℝ ∞ parameter :=
  ((smooth_delay.comp (contDiff_fst.comp contDiff_fst)).mul RayExtension.smooth_weight).prodMk
    (contDiff_snd.comp contDiff_fst)

theorem parameter_mem {z : PolarChart} (ht : z.1.2 ∈ Icc 0 1) : parameter z ∈ square :=
  ⟨⟨mul_nonneg (delay_mem _).1 joinBump.nonneg,
    (mul_le_of_le_one_left joinBump.nonneg (delay_mem _).2).trans joinBump.le_one⟩,ht⟩

theorem smooth_centerPoint : ContDiff ℝ ∞ centerPoint := by
  unfold centerPoint
  simp only [midpoint_eq_smul_add]
  exact (contDiff_const (c := (⅟ (2 : ℝ)))).smul ((contDiff_fst.comp contDiff_snd).add
    ((contDiff_fst.comp contDiff_snd).add FamilyInterpolation.smooth_chord))

theorem smooth_vector (H : Filling T) : ContDiff ℝ ∞ (vector H) :=
  (H.smooth.comp (smooth_parameter.prodMk smooth_centerPoint)).clm_apply (by fun_prop)

theorem vector_ne (H : Filling T) {z : PolarChart} (ht : z.1.2 ∈ Icc 0 1) (hu : z.2.2.2 ≠ 0) :
    vector H z ≠ 0 := fun h ↦ hu ((H.bijective _ (parameter_mem ht) _).1
      (h.trans (H.frame (parameter z,centerPoint z)).map_zero.symm))

def form (H : Filling T) : ThreeForm PolarChart := pull (vector H) DiskAngular.normalizedAngular

theorem smooth_form (H : Filling T) {z : PolarChart} (ht : z.1.2 ∈ Icc 0 1) (hu : z.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (form H) z := AngularPullback.contDiffAt_pull (smooth_vector H).contDiffAt
      (AngularPullback.smoothAt_normalizedAngular (vector_ne H ht hu))

theorem closed_form (H : Filling T) {z : PolarChart} (ht : z.1.2 ∈ Icc 0 1) (hu : z.2.2.2 ≠ 0) :
    extDeriv (form H) z = 0 :=
  AngularPullback.extDeriv_pull_angular (smooth_vector H).contDiffAt (vector_ne H ht hu)

def pairVector (H : Filling T) : PairChart → E := vector H ∘ LocalPropagator.polarCoords

theorem pair_formula (H : Filling T) (z : PairChart) : pairVector H z =
    H.frame ((delay z.1.1 * RayExtension.pairWeight z,z.1.2),midpoint ℝ z.2.1 z.2.2)
      (normalize (z.2.2-z.2.1)) := by
  simp [pairVector,vector,parameter,centerPoint,
    LocalPropagator.polarCoords,FamilyInterpolation.chord,RayExtension.weight,RayExtension.pairWeight,
    norm_smul_normalize]

theorem smooth_pairVector (H : Filling T) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    ContDiffAt ℝ ∞ (pairVector H) z :=
  (smooth_vector H).contDiffAt.comp z (LocalPropagator.smooth_polarCoords hd)

theorem pairVector_ne (H : Filling T) {z : PairChart} (ht : z.1.2 ∈ Icc 0 1) (hd : z.2.1 ≠ z.2.2) :
    pairVector H z ≠ 0 := vector_ne H (z := LocalPropagator.polarCoords z) ht
      ((normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hd.symm))

theorem interior_eq (H : Filling T) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    interior (form H) z = pull (pairVector H) DiskAngular.normalizedAngular z :=
  AngularPullback.pull_comp _ ((LocalPropagator.smooth_polarCoords hd).differentiableAt (by simp))
    ((smooth_vector H).differentiable (by simp) _)

theorem closed_interior (H : Filling T) {z : PairChart} (ht : z.1.2 ∈ Icc 0 1) (hd : z.2.1 ≠ z.2.2) :
    extDeriv (interior (form H)) z = 0 := by
  have he : interior (form H) =ᶠ[𝓝 z] pull (pairVector H) DiskAngular.normalizedAngular := by
    filter_upwards [(isOpen_ne_fun (f := fun v : PairChart ↦ v.2.1) (g := fun v ↦ v.2.2)
      (by fun_prop) (by fun_prop)).mem_nhds hd] with v hv using interior_eq H hv
  exact he.extDeriv_eq.trans (AngularPullback.extDeriv_pull_angular (smooth_pairVector H hd) (pairVector_ne H ht hd))

theorem pairVector_swap (H : Filling T) (z : PairChart) :
    pairVector H (ExteriorModel.swap z) = - pairVector H z := by
  rw [pair_formula,pair_formula]
  change H.frame ((delay z.1.1 * joinBump (z.2.1-z.2.2),z.1.2),midpoint ℝ z.2.2 z.2.1)
    (normalize (z.2.1-z.2.2)) = - H.frame ((_,_),_) _
  rw [← neg_sub z.2.2 z.2.1,joinBump.neg,normalize_neg,map_neg,midpoint_comm]
  rfl

theorem symmetric (H : Filling T) {z : PairChart} (ht : z.1.2 ∈ Icc 0 1) (hd : z.2.1 ≠ z.2.2) :
    pull ExteriorModel.swap (interior (form H)) z = interior (form H) z := by
  change (interior (form H) (ExteriorModel.swap z)).compContinuousLinearMap _ = _
  rw [interior_eq H (z := ExteriorModel.swap z) hd.symm,interior_eq H hd]
  change pull ExteriorModel.swap (pull (pairVector H) DiskAngular.normalizedAngular) z = _
  rw [AngularPullback.pull_comp _ (ExteriorModel.smooth_swap.differentiable (by simp) z)
    ((smooth_pairVector H (z := ExteriorModel.swap z) hd.symm).differentiableAt (by simp)),
    show pairVector H ∘ ExteriorModel.swap = fun w ↦ -pairVector H w from funext (pairVector_swap H)]
  exact AngularPullback.pull_angular_neg (pairVector_ne H ht hd)


/-- The polar chart of the cap uses the flattened radial parameter. -/
def capFrame (H : Filling T) (z : Base × E) := H.frame ((delay z.1.1,z.1.2),z.2)

theorem smooth_capFrame (H : Filling T) : ContDiff ℝ ∞ (capFrame H) :=
  H.smooth.comp (((smooth_delay.comp (contDiff_fst.comp contDiff_fst)).prodMk
    (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd)

theorem collision (H : Filling T) {z : PairChart} (ht : z.1.2 ∈ Icc 0 1) (hu : z.2.2 ≠ 0) :
    pull FamilyCollision.normalizedCollision (form H) z =
      pull (fun w : PairChart ↦ capFrame H (w.1,w.2.1) w.2.2) DiskAngular.normalizedAngular z := by
  let j := FamilyCollision.normalizedCollision
  have hj := FamilyCollision.smooth_normalizedCollision hu
  have hf : ContDiff ℝ ∞ (fun w : PairChart ↦ capFrame H (w.1,w.2.1) w.2.2) :=
    ((smooth_capFrame H).comp (f := fun w : PairChart ↦ (w.1,w.2.1)) (by fun_prop)).clm_apply (by fun_prop)
  change pull j (pull (vector H) DiskAngular.normalizedAngular) z = _
  rw [AngularPullback.pull_comp _ (hj.differentiableAt (by simp)) ((smooth_vector H).differentiable (by simp) _)]
  apply AngularPullback.pull_angular_eq_of_eqOn (s := univ) (uniqueDiffWithinAt_univ) trivial
    (((smooth_vector H).contDiffAt.comp z hj).differentiableAt (by simp)) (hf.differentiable (by simp) z)
  · exact vector_ne H (z := j z) ht ((normalize_eq_zero_iff _).not.mpr hu)
  · exact fun h ↦ hu ((H.bijective (delay z.1.1,z.1.2) ⟨delay_mem _,ht⟩ z.2.1).1
      (h.trans (capFrame H (z.1,z.2.1)).map_zero.symm))
  · intro w _
    have hw : joinBump 0 = 1 := joinBump.one_of_mem_closedBall (by simp [joinBump])
    simp [Function.comp_apply,FamilyCollision.normalizedCollision,vector,parameter,centerPoint,
      RayExtension.weight,FamilyInterpolation.chord,hw,capFrame,LocalPropagator.normalize_apply_normalize]

theorem pairVector_far (H : Filling T) {z : PairChart} (ht : z.1.2 ∈ Icc 0 1)
    (he : 14 < ExteriorModel.extent z) :
    pairVector H z = normalize (z.2.2-z.2.1) := by
  rw [pair_formula]
  by_cases hd : 6 ≤ ExteriorModel.length z
  · rw [RayExtension.pairWeight_long hd,mul_zero,H.center]
    rfl
  · obtain ⟨c,hc,hfix⟩ := H.collar
    have hm : c < ‖midpoint ℝ z.2.1 z.2.2‖ := by
      have hx := norm_sub_norm_le z.2.1 (midpoint ℝ z.2.1 z.2.2)
      have hy := norm_sub_norm_le z.2.2 (midpoint ℝ z.2.1 z.2.2)
      rw [← dist_eq_norm, dist_left_midpoint, dist_eq_norm, norm_sub_rev z.2.1 z.2.2] at hx
      rw [← dist_eq_norm, dist_right_midpoint, dist_eq_norm, norm_sub_rev z.2.1 z.2.2] at hy
      norm_num at hx hy
      change ¬ 6 ≤ ‖z.2.2-z.2.1‖ at hd
      rcases lt_max_iff.mp he with he | he <;> linarith
    have hq := parameter_mem (z := LocalPropagator.polarCoords z) ht
    unfold parameter at hq
    rw [RayExtension.weight_coordinates] at hq
    change (delay z.1.1 * RayExtension.pairWeight z,z.1.2) ∈ square at hq
    rw [hfix _ hq _ hm]
    rfl

theorem exterior (H : Filling T) {z : PairChart} (ht : z.1.2 ∈ Icc 0 1) (hd : z.2.1 ≠ z.2.2)
    (he : 14 < ExteriorModel.extent z) : interior (form H) z =
    pull (fun w : PairChart ↦ w.2.2-w.2.1) DiskAngular.normalizedAngular z := by
  rw [interior_eq H hd]
  let S : Set PairChart := (univ ×ˢ Icc (0:ℝ) 1) ×ˢ univ
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one).prod uniqueDiffOn_univ
  have hO : IsOpen {w : PairChart | 14 < ExteriorModel.extent w} :=
    isOpen_lt continuous_const ExteriorModel.continuous_extent
  have hz : z ∈ S := ⟨⟨trivial,ht⟩,trivial⟩
  apply AngularPullback.pull_angular_eq_of_eqOn (s := S ∩ {w | 14 < ExteriorModel.extent w})
    ((hS.inter hO) z ⟨hz,he⟩) ⟨hz,he⟩ ((smooth_pairVector H hd).differentiableAt (by simp))
    (by fun_prop) (pairVector_ne H ht hd) (sub_ne_zero.mpr hd.symm)
  intro w hw
  change normalize (pairVector H w) = normalize (w.2.2-w.2.1)
  rw [pairVector_far H hw.1.1.2 hw.2,normalize_normalize]

def periodVector : PolarChart := ((0,1),0,0,0)

theorem form_periodic (H : Filling T) (z : PolarChart) :
    form H (z + periodVector) = form H z := by
  have hv (w : PolarChart) : vector H (w + periodVector) = vector H w := by
    change H.frame ((delay (w.1.1+0) * RayExtension.weight (w+periodVector),w.1.2+1),centerPoint (w+periodVector))
      (w.2.2.2+0) = _
    have hw : RayExtension.weight (w + periodVector) = RayExtension.weight w := by
      simp [RayExtension.weight,FamilyInterpolation.chord,periodVector]
    have hm : centerPoint (w + periodVector) = centerPoint w := by
      simp [centerPoint,FamilyInterpolation.chord,periodVector]
    simp only [add_zero,hw,hm]
    exact congrArg (fun A : E →L[ℝ] E ↦ A w.2.2.2) (H.periodic _ _ _)
  have hD : fderiv ℝ (vector H) (z + periodVector) = fderiv ℝ (vector H) z := by
    rw [← fderiv_comp_add_right (f := vector H) (x := z) periodVector]
    exact congrArg (fun f : PolarChart → E ↦ fderiv ℝ f z) (funext hv)
  change (DiskAngular.normalizedAngular (vector H (z + periodVector))).compContinuousLinearMap _ = _
  rw [hv,hD]
  rfl

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutCap
