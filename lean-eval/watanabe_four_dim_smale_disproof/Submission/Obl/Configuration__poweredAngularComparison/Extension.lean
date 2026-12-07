import Submission.Obl.Configuration__poweredAngularComparison.Exterior
import Submission.Obl.Configuration__poweredAngularComparison.EndCorrection

/-!
# Correcting the last end of the reference cylinder

The difference at time one is supported on configurations with both points
in a common fixed ball. Its smooth extension to radius zero permits the
translation average right up to the collision face.
-/

namespace Submission.Obl.Configuration__poweredAngularComparison

open Submission.Lib TetrahedronIntegral TetrahedronDegree DiskAngular
open Submission.Obl.Configuration__existsClutchingPropagator
open Set Filter Topology NormedSpace
open scoped ContDiff

noncomputable section

variable {p : SmoothLoop} (G : DirectionMap p) (w : Propagator p)

def endpointDifference : ThreeForm Model := (G.degree : ℝ) • modelPropagator w - pull (modelTime 1) (reference G)

theorem endpointDifference_regular {m : Model} (hm : valid m.1) :
    ContDiffAt ℝ ∞ (endpointDifference G w) m ∧ extDeriv (endpointDifference G w) m = 0 := by
  have h := smooth_modelPropagator w hm
  obtain ⟨hs,hd⟩ := reference_regular G (z := modelTime 1 m) hm
  have ht := smooth_modelTime 1
  have hw : ContDiffAt ℝ ∞ ((G.degree : ℝ) • modelPropagator w) m :=
    (contDiffAt_const (c := (G.degree : ℝ))).smul h
  have hdw : extDeriv ((G.degree : ℝ) • modelPropagator w) m = 0 := by
    rw [extDeriv_smul,closed_modelPropagator w hm,smul_zero]
  exact ⟨hw.sub (smoothAt_pull hs ht.contDiffAt),closed_sub (hw.differentiableAt (by simp))
    ((smoothAt_pull hs ht.contDiffAt).differentiableAt (by simp)) hdw (closed_pull ht.contDiffAt hs hd)⟩

theorem endpointDifference_bounded : ∃ R > (20 : ℝ), ∀ m : Model, valid m.1 →
    R < pairBound m → endpointDifference G w m = 0 := by
  obtain ⟨S,hS,href⟩ := reference_exterior G
  obtain ⟨T,hT,hw⟩ := modelPropagator_exterior w
  let R := max S T
  have hpos {m : Model} (hm : valid m.1) (hr : 0 < m.1.2.1) (hf : R < pairBound m) :
      endpointDifference G w m = 0 := by
    have h := href (modelTime 1 m) hm hr ((le_max_left S T).trans_lt hf)
    have he : pull (modelTime 1) (reference G) m = (G.degree : ℝ) • pull (exteriorVector p) normalizedAngular m := by
      change (reference G (modelTime 1 m)).compContinuousLinearMap _ = _
      rw [h]
      change pull (modelTime 1) (directionForm G.degree modelClock (exteriorVector p ∘ forgetTime)) m = _
      have hne := exteriorVector_ne p hm hr ((hS.trans_le (le_max_left S T)).trans hf)
      rw [pull_directionForm (v := exteriorVector p ∘ forgetTime) _ ((smooth_modelTime 1).differentiable (by simp) _)
        smooth_modelClock.contDiffAt ((exteriorVector_smooth p (z := m) hm.2.2).comp
          (modelTime 1 m) smooth_forgetTime.contDiffAt) hne]
      exact directionForm_finish G.degree (exteriorVector_smooth p hm.2.2) hne
    change (G.degree : ℝ) • modelPropagator w m - pull (modelTime 1) (reference G) m = 0
    rw [hw m hm hr ((le_max_right S T).trans_lt hf),he,sub_self]
  refine ⟨R,hS.trans_le (le_max_left S T),?_⟩
  intro m hm hf
  rcases hm.2.1.eq_or_lt with hzero | hr
  · let ray (r : ℝ) : Model := ((m.1.1,r,m.1.2.2),m.2)
    have hc : Continuous ray := by unfold ray; fun_prop
    have he : ray 0 = m := by simp [ray,hzero]
    have ht : Tendsto ray (𝓝[>] 0) (𝓝 m) := he ▸ hc.continuousAt.continuousWithinAt
    apply tendsto_nhds_unique (((endpointDifference_regular G w hm).1.continuousAt.tendsto).comp ht)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,ht.eventually ((continuous_pairBound hm.2.2).eventually_const_lt hf)] with r hr hR
    exact (hpos (m := ray r) ⟨hm.1,le_of_lt hr,hm.2.2⟩ hr hR).symm
  · exact hpos hm hr hf

def correctionRadius : ℝ := (endpointDifference_bounded G w).choose

theorem radius_gt : 20 < correctionRadius G w := (endpointDifference_bounded G w).choose_spec.1

theorem radius_nonneg : 0 ≤ correctionRadius G w := le_of_lt ((by norm_num : (0:ℝ)<20).trans (radius_gt G w))

theorem difference_zero {m : Model} (hm : valid m.1) (hR : correctionRadius G w < pairBound m) :
    endpointDifference G w m = 0 := (endpointDifference_bounded G w).choose_spec.2 _ hm hR

private theorem difference_zero_translation {s : Shape} (hs : valid s) {x : E} (h : correctionRadius G w < ‖x‖) :
    endpointDifference G w (s,x) = 0 :=
  difference_zero G w hs (h.trans_le (le_max_left _ _))

def cylinderForm : ThreeForm Cylinder := reference G + endCorrection (correctionRadius G w) (radius_nonneg G w)
  (endpointDifference G w)

theorem cylinderForm_regular {z : Cylinder} (hz : valid z.1.2) :
    ContDiffAt ℝ ∞ (cylinderForm G w) z ∧ extDeriv (cylinderForm G w) z = 0 := by
  obtain ⟨hs,hc⟩ := reference_regular G hz
  obtain ⟨ht,hd⟩ := endCorrection_regular (z := z) (radius_nonneg G w)
    (fun b ↦ endpointDifference_regular G w (m := (z.1.2,b)) hz)
    (fun b hb ↦ difference_zero_translation G w hz hb)
  exact ⟨hs.add ht,(extDeriv_add (hs.differentiableAt (by simp))
    (ht.differentiableAt (by simp))).trans (by rw [hc,hd,add_zero])⟩

theorem cylinderForm_start {m : Model} (hm : valid m.1) :
    pull (modelTime 0) (cylinderForm G w) m = modelAngular G m := by
  change pull (modelTime 0) (fun z ↦ reference G z + _) m = _
  rw [pull_add, endCorrection_start,add_zero,reference_start G hm]

theorem cylinderForm_finish {m : Model} (hm : valid m.1) :
    pull (modelTime 1) (cylinderForm G w) m = (G.degree : ℝ) • modelPropagator w m := by
  change pull (modelTime 1) (fun z ↦ reference G z + _) m = _
  rw [pull_add, endCorrection_finish (radius_nonneg G w) (fun b hb ↦ difference_zero_translation G w hm hb)]
  simp [endpointDifference]

private theorem radius_le_twice {m : Model} (hm : valid m.1) : m.1.2.1 ≤ 2 * pairBound m := by
  rw [← modelPair_length hm]
  have h := norm_sub_le (modelPair m).2.2 (modelPair m).2.1
  unfold pairBound
  linarith [le_max_left ‖(modelPair m).2.1‖ ‖(modelPair m).2.2‖,le_max_right ‖(modelPair m).2.1‖ ‖(modelPair m).2.2‖]

theorem cylinderForm_exterior : ∃ R > (20 : ℝ), ∀ z : Cylinder, valid z.1.2 → 0 < z.1.2.2.1 →
    R < pairBound (forgetTime z) →
    cylinderForm G w z = directionForm G.degree modelClock (exteriorVector p ∘ forgetTime) z := by
  obtain ⟨S,hS,href⟩ := reference_exterior G
  let R := correctionRadius G w
  have hc {z : Cylinder} (hz : valid z.1.2) (h : 3*R+4 < pairBound (forgetTime z)) :
      endCorrection R (radius_nonneg G w) (endpointDifference G w) z = 0 := by
    by_cases hb : R+4 < ‖z.2‖
    · exact endCorrection_outside (radius_nonneg G w) _ hb
    have hr : 2*R < z.1.2.2.1 := by
      have hy := norm_add_le z.2 (z.1.2.2.1 • NormedSpace.normalize z.1.2.2.2)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hz.2.1,norm_normalize hz.2.2,mul_one] at hy
      have hm : 3*R+4 < max ‖z.2‖ ‖z.2 + z.1.2.2.1 • NormedSpace.normalize z.1.2.2.2‖ := h
      rcases lt_max_iff.mp hm with hl | hl <;> linarith [show 0 ≤ R from radius_nonneg G w]
    have hsamp (x : E) : endpointDifference G w (z.1.2,x) = 0 :=
      difference_zero G w hz (by linarith [radius_le_twice (m := (z.1.2,x)) hz])
    change (endCorrection R (radius_nonneg G w) (endpointDifference G w) z) = _
    have he := endCorrection_zero_trace (f := id) (y := z) (radius_nonneg G w) differentiableAt_id
      (δ := endpointDifference G w) (fun b ↦ (endpointDifference_regular G w (m := (z.1.2,b)) hz).1)
      (fun b hb ↦ by change (endpointDifference G w (z.1.2,b z)).compContinuousLinearMap _ = _; rw [hsamp]; ext1; rfl)
    unfold pull at he
    rw [fderiv_id] at he
    exact he
  refine ⟨max S (3*R+4),hS.trans_le (le_max_left ..),?_⟩
  intro z hz hr h
  change reference G z + _ = _
  rw [hc hz ((le_max_right _ _).trans_lt h),add_zero,href z hz hr ((le_max_left _ _).trans_lt h)]

end
end Submission.Obl.Configuration__poweredAngularComparison
