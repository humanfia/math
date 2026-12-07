import Submission.Obl.Configuration__existsClutchingPropagator.Geometry
import Submission.Obl.Configuration__existsClutchingPropagator.Transport

/-!
# Interpolating the angular forms on a bounded chord annulus

In the translation region the input to the average is the difference of
the two forms with a compact cutoff on the first endpoint. The cutoff is
one everywhere this difference can be nonzero for these chord lengths.
-/

namespace Submission.Obl.Configuration__existsClutchingPropagator

open Submission.Lib.TetrahedronIntegral Set Filter Metric Topology
open scoped ContDiff

noncomputable section

def joinBump : ContDiffBump (0 : E) := ⟨5,6,by norm_num,by norm_num⟩
def shiftBump : ContDiffBump (0 : E) := ⟨7,8,by norm_num,by norm_num⟩
def scaleBump : ContDiffBump (0 : E) := ⟨9,10,by norm_num,by norm_num⟩
def supportBump : ContDiffBump (0 : E) := ⟨20,21,by norm_num,by norm_num⟩

def radial (b : ContDiffBump (0 : E)) (z : ChordChart) := b z.1.2
def complement (b : ContDiffBump (0 : E)) (z : ChordChart) := 1 - radial b z

theorem smooth_radial (b : ContDiffBump (0 : E)) : ContDiff ℝ ∞ (radial b) :=
  b.contDiff.comp (contDiff_snd.comp contDiff_fst)
theorem smooth_complement (b : ContDiffBump (0 : E)) : ContDiff ℝ ∞ (complement b) :=
  contDiff_const.sub (smooth_radial b)

theorem radial_near_one (b : ContDiffBump (0 : E)) {z : ChordChart} (hr : ‖z.1.2‖ < b.rIn) :
    radial b =ᶠ[𝓝 z] fun _ ↦ 1 :=
  (b.eventuallyEq_one_of_mem_ball (by simpa using hr)).comp_tendsto
    (continuous_snd.comp continuous_fst).continuousAt

theorem radial_near_zero (b : ContDiffBump (0 : E)) {z : ChordChart} (hr : b.rOut < ‖z.1.2‖) :
    radial b =ᶠ[𝓝 z] fun _ ↦ 0 := by
  filter_upwards [((continuous_snd.comp continuous_fst).norm.continuousAt (x := z)).eventually_const_lt hr]
    with w hw
  exact b.zero_of_le_dist (by simpa using hw.le)

theorem complement_near_one (b : ContDiffBump (0 : E)) {z : ChordChart} (hr : b.rOut < ‖z.1.2‖) :
    complement b =ᶠ[𝓝 z] fun _ ↦ 1 := by
  filter_upwards [radial_near_zero b hr] with w hw
  simp [complement,hw]

theorem complement_near_zero (b : ContDiffBump (0 : E)) {z : ChordChart} (hr : ‖z.1.2‖ < b.rIn) :
    complement b =ᶠ[𝓝 z] fun _ ↦ 0 := by
  filter_upwards [radial_near_one b hr] with w hw
  simp [complement,hw]

def sourceForm (p : SmoothLoop) (z : ChordChart) := supportBump z.2 • chordDifference p z

theorem source_support (p : SmoothLoop) (q : Base × E) (b : E) (hr : 21 < ‖b‖) :
    sourceForm p (q,b) = 0 := by
  have he : supportBump b = 0 := supportBump.zero_of_le_dist (by simpa [supportBump] using hr.le)
  simp [sourceForm,he]

theorem source_eq (p : SmoothLoop) {z : ChordChart} (hq : z.1.1 ∈ square)
    (hn : z.1.2 ≠ 0) (hr : ‖z.1.2‖ < 11) :
    sourceForm p z = chordDifference p z := by
  rcases le_or_gt ‖z.2‖ 20 with h | h
  · have h1 := supportBump.one_of_mem_closedBall (x := z.2) (by simpa [supportBump] using h)
    simp [sourceForm,h1]
  · simp [sourceForm,chord_far p hq hn (by linarith)]

theorem source_smooth (p : SmoothLoop) {z : ChordChart} (hq : z.1.1 ∈ square)
    (hr : 4 < ‖z.1.2‖) : ContDiffAt ℝ ∞ (sourceForm p) z :=
  (supportBump.contDiff.comp contDiff_snd).contDiffAt.smul (chord_smooth_closed p hq hr).1

private theorem source_closed (p : SmoothLoop) {z : ChordChart} (hq : z.1.1 ∈ square)
    (hr : 4 < ‖z.1.2‖) (hh : ‖z.1.2‖ < 11) : extDeriv (sourceForm p) z = 0 := by
  have hnorm : Continuous (fun w : ChordChart ↦ ‖w.1.2‖) := (continuous_snd.comp continuous_fst).norm
  obtain ⟨hs,hd⟩ := chord_smooth_closed p hq hr
  refine (extDeriv_eq_within ((source_smooth p hq hr).differentiableAt (by simp))
    (hs.differentiableAt (by simp)) (S := onSquare) ⟨⟨hq,trivial⟩,trivial⟩
    (unique_onSquare _ ⟨⟨hq,trivial⟩,trivial⟩) ?_).trans hd
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hnorm.continuousAt.eventually_lt_const hh),
    nhdsWithin_le_nhds (hnorm.continuousAt.eventually_const_lt hr)] with w hw hb ha
  exact source_eq p hw.1.1 (norm_pos_iff.mp (lt_trans (by norm_num : (0:ℝ)<4) ha)) hb

def moved (p : SmoothLoop) :=
  transport (complement shiftBump) (radial scaleBump) (sourceForm p)

theorem moved_small (p : SmoothLoop) {z : ChordChart} (hr : ‖z.1.2‖ < 7) :
    moved p z = sourceForm p z :=
  transport_identity (complement_near_zero shiftBump hr)
    (radial_near_one scaleBump (by change ‖_‖ < 9; linarith)) _

theorem moved_large (p : SmoothLoop) {z : ChordChart} (hr : 10 < ‖z.1.2‖) :
    moved p z = 0 := by simp [moved,transport,(radial_near_zero scaleBump hr).self_of_nhds]

private theorem moved_smooth_closed (p : SmoothLoop) {z : ChordChart} (hq : z.1.1 ∈ square)
    (hr : 4 < ‖z.1.2‖) : ContDiffAt ℝ ∞ (moved p) z ∧ extDeriv (moved p) z = 0 := by
  by_cases hh : ‖z.1.2‖ < 11
  · apply transport_smooth_closed (smooth_complement _) (smooth_radial _)
      (fun _ ↦ scaleBump.nonneg) _ (fun _ ↦ source_smooth p hq hr)
      (fun _ ↦ source_closed p hq hr hh) (source_support p)
    intro hk
    apply complement_near_one
    change 8 < ‖z.1.2‖
    by_contra! h
    have he := (radial_near_one scaleBump (z := z) (by change ‖_‖ < 9; linarith)).self_of_nhds
    linarith
  · have he : moved p =ᶠ[𝓝 z] 0 := by
      filter_upwards [((continuous_snd.comp continuous_fst).norm.continuousAt (x := z)).eventually_const_lt
        (show 10 < ‖z.1.2‖ by linarith)] with w hw
      exact moved_large p hw
    exact ⟨contDiffAt_const.congr_of_eventuallyEq he,he.extDeriv_eq.trans (by
      simp [extDeriv,← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply])⟩

def correction (p : SmoothLoop) (z : ChordChart) :=
  complement joinBump z • (moved p z - chordDifference p z)

theorem correction_near_short (p : SmoothLoop) {z : ChordChart} (hr : ‖z.1.2‖ < 5) :
    correction p =ᶠ[𝓝 z] 0 := by
  filter_upwards [complement_near_zero joinBump hr] with w hw
  simp [correction,hw]

theorem correction_short (p : SmoothLoop) {z : ChordChart} (hq : z.1.1 ∈ square)
    (hr : ‖z.1.2‖ < 7) : correction p z = 0 := by
  by_cases h : ‖z.1.2‖ < 5
  · exact (correction_near_short p h).self_of_nhds
  · have hn : z.1.2 ≠ 0 := norm_pos_iff.mp (by linarith)
    simp [correction,moved_small p hr,source_eq p hq hn (by linarith)]

theorem correction_smooth_closed (p : SmoothLoop) {z : ChordChart} (hq : z.1.1 ∈ square) :
    ContDiffAt ℝ ∞ (correction p) z ∧ extDeriv (correction p) z = 0 := by
  have hzero : extDeriv (0 : ThreeForm ChordChart) z = 0 := by
    simp [extDeriv,← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  by_cases h : ‖z.1.2‖ < 5
  · have he := correction_near_short p h
    exact ⟨contDiffAt_const.congr_of_eventuallyEq he,he.extDeriv_eq.trans hzero⟩
  have hr : 4 < ‖z.1.2‖ := by linarith
  obtain ⟨ha,had⟩ := moved_smooth_closed p hq hr
  obtain ⟨hb,hbd⟩ := chord_smooth_closed p hq hr
  have hs : ContDiffAt ℝ ∞ (correction p) z :=
    (smooth_complement joinBump).contDiffAt.smul (ha.sub hb)
  refine ⟨hs,?_⟩
  by_cases hshort : ‖z.1.2‖ < 7
  · refine (extDeriv_eq_within (β := 0) (hs.differentiableAt (by simp)) (differentiableAt_const _)
      (S := onSquare) ⟨⟨hq,trivial⟩,trivial⟩ (unique_onSquare _ ⟨⟨hq,trivial⟩,trivial⟩) ?_).trans hzero
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (((continuous_snd.comp continuous_fst).norm.continuousAt (x := z)).eventually_lt_const hshort)]
      with w hw hw'
    exact correction_short p hw.1.1 hw'
  · have he : correction p =ᶠ[𝓝 z] fun w ↦ moved p w - chordDifference p w := by
      filter_upwards [complement_near_one joinBump (z := z) (by change 6 < ‖_‖; linarith)] with w hw
      simp [correction,hw]
    exact he.extDeriv_eq.trans (closed_sub (ha.differentiableAt (by simp))
      (hb.differentiableAt (by simp)) had hbd)

theorem correction_exterior (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hne : z.2.1 ≠ z.2.2) (hfar : 50 < max ‖z.2.1‖ ‖z.2.2‖) :
    correction p (toChord z) = -(chordDifference p (toChord z)) := by
  let w := toChord z
  change correction p w = -(chordDifference p w)
  by_cases hr : 10 < ‖w.1.2‖
  · simp [correction,moved_large p hr,(complement_near_one joinBump (z := w)
      (by change 6 < ‖_‖; linarith)).self_of_nhds]
  · have hh : ‖z.2.2‖ ≤ ‖z.2.1‖ + ‖w.1.2‖ := by simpa [w,toChord] using norm_add_le z.2.1 (z.2.2-z.2.1)
    have hm : 30 < ‖w.2‖ := by change 30 < ‖z.2.1‖; rcases lt_max_iff.mp hfar with h|h <;> linarith
    have h0 : chordDifference p w = 0 := chord_far p hq (sub_ne_zero.mpr hne.symm) (by linarith)
    have hl : |complement shiftBump w| ≤ 1 := by
      rw [abs_le]; dsimp [complement,radial]
      constructor <;> linarith [shiftBump.le_one (x := w.1.2),shiftBump.nonneg (x := w.1.2)]
    have hk : |radial scaleBump w| ≤ 1 := by
      rw [radial,abs_of_nonneg scaleBump.nonneg]; exact scaleBump.le_one
    have ht : moved p w = 0 := transport_zero_far hl hk (source_support p w.1) (by linarith)
    simp [correction,ht,h0]

end
end Submission.Obl.Configuration__existsClutchingPropagator
