import Submission.Obl.Configuration__poweredAngularComparison.TimeDifference

/-!
# Polar coordinates with a free translation coordinate

The direction variable in this chart ranges through punctured four-space.
Normalization before evaluation retains precisely the tangential polar form.
The translation coordinate is last so closed forms may be transported in it.
-/

namespace Submission.Obl.Configuration__poweredAngularComparison

open Submission.Lib TetrahedronIntegral TetrahedronDegree DiskAngular
open Submission.Obl.Configuration__existsClutchingPropagator
open Set Filter Topology NormedSpace
open scoped ContDiff

noncomputable section

abbrev Shape := Base × ℝ × E
abbrev Model := Shape × E
abbrev Cylinder := (ℝ × Shape) × E

def valid (s : Shape) : Prop := s.1 ∈ square ∧ 0 ≤ s.2.1 ∧ s.2.2 ≠ 0

def modelPolar (z : Model) : PolarChart := (z.1.1,z.2,z.1.2.1,normalize z.1.2.2)
def modelPair (z : Model) : PairChart := (z.1.1,z.2,z.2 + z.1.2.1 • normalize z.1.2.2)
def forgetTime (z : Cylinder) : Model := (z.1.2,z.2)
def modelTime (a : ℝ) (z : Model) : Cylinder := ((a,z.1),z.2)
def modelClock (z : Cylinder) := z.1.1

theorem smooth_modelTime (a : ℝ) : ContDiff ℝ ∞ (modelTime a) := by unfold modelTime; fun_prop
theorem smooth_forgetTime : ContDiff ℝ ∞ forgetTime := by unfold forgetTime; fun_prop
theorem smooth_modelClock : ContDiff ℝ ∞ modelClock := by unfold modelClock; fun_prop

theorem smooth_modelPolar {z : Model} (hz : z.1.2.2 ≠ 0) : ContDiffAt ℝ ∞ modelPolar z := by
  have hd : ContDiff ℝ ∞ (fun w : Model ↦ w.1.2.2) := by fun_prop
  unfold modelPolar
  exact (contDiff_fst.comp contDiff_fst).contDiffAt.prodMk
    (contDiffAt_snd.prodMk ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).contDiffAt.prodMk
      ((smooth_normalize hz).comp (f := fun w : Model ↦ w.1.2.2) z hd.contDiffAt)))

theorem smooth_modelPair {z : Model} (hz : z.1.2.2 ≠ 0) : ContDiffAt ℝ ∞ modelPair z := by
  have h : ContDiff ℝ ∞ (fun z : PolarChart ↦ (z.1,z.2.1,z.2.1 + z.2.2.1 • z.2.2.2)) := by fun_prop
  exact h.contDiffAt.comp z (smooth_modelPolar hz)

theorem modelPair_length {z : Model} (hz : valid z.1) : ‖(modelPair z).2.2 - (modelPair z).2.1‖ = z.1.2.1 := by
  simp [modelPair,norm_smul,Real.norm_eq_abs,abs_of_nonneg hz.2.1,norm_normalize hz.2.2]

theorem modelPair_distinct {z : Model} (hn : z.1.2.2 ≠ 0) (hr : 0 < z.1.2.1) :
    (modelPair z).2.1 ≠ (modelPair z).2.2 := by
  intro h
  have he : z.1.2.1 • normalize z.1.2.2 = 0 := by simpa [modelPair] using (sub_eq_zero.mpr h.symm)
  exact smul_ne_zero hr.ne' ((normalize_eq_zero_iff _).not.mpr hn) he

theorem polar_after_pair {z : Model} (hu : z.1.2.2 ≠ 0) (hr : 0 < z.1.2.1) :
    pairPolar ∘ modelPair =ᶠ[𝓝 z] modelPolar := by
  have hs : Continuous (fun z : Model ↦ z.1.2.1) := by fun_prop
  have hd : Continuous (fun z : Model ↦ z.1.2.2) := by fun_prop
  filter_upwards [hs.continuousAt.eventually_const_lt hr,hd.continuousAt.eventually_ne hu] with y hy hn
  simp only [Function.comp_apply,modelPolar,modelPair,pairPolar,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_of_pos hy,norm_normalize hn,mul_one,
    normalize_smul_of_pos hy,normalize_normalize]

theorem modelPolar_interior (η : ThreeForm PolarChart) {z : Model} (hu : z.1.2.2 ≠ 0) (hr : 0 < z.1.2.1) :
    pull modelPolar η z = pull modelPair (interior η) z := by
  change _ = pull modelPair (pull pairPolar η) z
  rw [pull_compose _ ((smooth_modelPair hu).differentiableAt (by simp))
    ((smoothAt_pairPolar (modelPair_distinct hu hr)).differentiableAt (by simp))]
  have he := polar_after_pair hu hr
  simp only [pull,he.self_of_nhds,he.fderiv_eq]

def modelPropagator {p : SmoothLoop} (w : Propagator p) : ThreeForm Model := pull modelPolar w.form

theorem smooth_modelPropagator {p : SmoothLoop} (w : Propagator p) {z : Model} (hz : valid z.1) :
    ContDiffAt ℝ ∞ (modelPropagator w) z :=
  smoothAt_pull (w.smooth (modelPolar z) hz.1 hz.2.1 (norm_normalize hz.2.2)) (smooth_modelPolar hz.2.2)

private theorem closed_modelPropagator_pos {p : SmoothLoop} (w : Propagator p) {z : Model} (hz : valid z.1)
    (hr : 0 < z.1.2.1) : extDeriv (modelPropagator w) z = 0 := by
  have hs : Continuous (fun z : Model ↦ z.1.2.1) := by fun_prop
  have hd : Continuous (fun z : Model ↦ z.1.2.2) := by fun_prop
  have he : modelPropagator w =ᶠ[𝓝 z] pull modelPair (interior w.form) := by
    filter_upwards [hs.continuousAt.eventually_const_lt hr,hd.continuousAt.eventually_ne hz.2.2] with y hy hn
    exact modelPolar_interior _ hn hy
  have hn := modelPair_distinct (z := z) hz.2.2 hr
  have hP := smoothAt_pairPolar hn
  have hw := w.smooth (pairPolar (modelPair z)) hz.1 (norm_nonneg _) (norm_normalize (sub_ne_zero.mpr hn.symm))
  exact he.extDeriv_eq.trans (closed_pull (smooth_modelPair hz.2.2)
    (smoothAt_pull hw hP) (w.closed _ hz.1 hn))

theorem closed_modelPropagator {p : SmoothLoop} (w : Propagator p) {z : Model} (hz : valid z.1) :
    extDeriv (modelPropagator w) z = 0 := by
  rcases hz.2.1.eq_or_lt with he | hr
  · let ray (r : ℝ) : Model := ((z.1.1,r,z.1.2.2),z.2)
    have hray : Continuous ray := by unfold ray; fun_prop
    have he' : ray 0 = z := by simp [ray,he]
    let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 3) ℝ Model ℝ
    have hc : ContinuousAt (extDeriv (modelPropagator w)) z :=
      L.continuous.continuousAt.comp ((smooth_modelPropagator w hz).fderiv_right (m := 1) (by simp)).continuousAt
    have hlim : Tendsto (extDeriv (modelPropagator w) ∘ ray) (𝓝[>] 0) (𝓝 (extDeriv (modelPropagator w) z)) :=
      hc.tendsto.comp (he' ▸ hray.continuousAt.continuousWithinAt (s := Ioi 0))
    apply tendsto_nhds_unique hlim
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (closed_modelPropagator_pos w (z := ray r) ⟨hz.1,le_of_lt hr,hz.2.2⟩ hr).symm
  · exact closed_modelPropagator_pos w hz hr

end
end Submission.Obl.Configuration__poweredAngularComparison
