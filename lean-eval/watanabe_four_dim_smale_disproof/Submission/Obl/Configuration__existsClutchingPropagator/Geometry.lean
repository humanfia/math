import Submission.Obl.Configuration__existsClutchingPropagator.LocalAngular

namespace Submission.Obl.Configuration__existsClutchingPropagator

open Submission.Lib TetrahedronIntegral Set Filter Topology Metric
open scoped ContDiff unitInterval

noncomputable section

section Forms
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem closed_pull {f : X → Y} {η : ThreeForm Y} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hs : ContDiffAt ℝ ∞ η (f x)) (hd : extDeriv η (f x) = 0) :
    extDeriv (pull f η) x = 0 := by
  exact (extDeriv_pullback (f := f) (hs.differentiableAt (by simp)) hf (by simp)).trans
    (by rw [hd]; ext1; rfl)

theorem closed_sub {α β : ThreeForm X} {z : X}
    (ha : DifferentiableAt ℝ α z) (hb : DifferentiableAt ℝ β z)
    (hda : extDeriv α z = 0) (hdb : extDeriv β z = 0) :
    extDeriv (fun y ↦ α y - β y) z = 0 := by
  simp only [extDeriv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply] at *
  rw [fderiv_fun_sub ha hb,map_sub,hda,hdb,sub_self]

theorem extDeriv_eq_within {α β : ThreeForm X} {z : X} {S : Set X}
    (ha : DifferentiableAt ℝ α z) (hb : DifferentiableAt ℝ β z)
    (hz : z ∈ S) (hS : UniqueDiffWithinAt ℝ S z) (he : α =ᶠ[𝓝[S] z] β) :
    extDeriv α z = extDeriv β z := by
  have hd := he.fderivWithin_eq (𝕜 := ℝ) (he.self_of_nhdsWithin hz)
  rw [ha.fderivWithin hS,hb.fderivWithin hS] at hd
  simp only [extDeriv,hd]

theorem pull_sub (f : X → Y) (α β : ThreeForm Y) (z : X) :
    pull f (fun y ↦ α y - β y) z = pull f α z - pull f β z := by ext1; rfl

theorem pull_add (f : X → Y) (α β : ThreeForm Y) (z : X) :
    pull f (fun y ↦ α y + β y) z = pull f α z + pull f β z := by ext1; rfl

theorem pull_smul (f : X → Y) (c : Y → ℝ) (α : ThreeForm Y) (z : X) :
    pull f (fun y ↦ c y • α y) z = c (f z) • pull f α z := by ext1; rfl

end Forms

abbrev ChordChart := (Base × E) × E

/-- Coordinates consisting of parameters, the chord, and the first endpoint. -/
def toChord (z : PairChart) : ChordChart := ((z.1,z.2.2-z.2.1), z.2.1)
def fromChord (z : ChordChart) : PairChart := (z.1.1,z.2,z.2+z.1.2)

theorem smooth_toChord : ContDiff ℝ ∞ toChord := by unfold toChord; fun_prop
theorem smooth_fromChord : ContDiff ℝ ∞ fromChord := by unfold fromChord; fun_prop

theorem fromChord_toChord : fromChord ∘ toChord = id := by
  funext z
  simp [fromChord,toChord]

abbrev onSquare : Set ChordChart := (square ×ˢ univ) ×ˢ univ

theorem unique_onSquare : UniqueDiffOn ℝ onSquare :=
  ((((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)).prod uniqueDiffOn_univ).prod
    uniqueDiffOn_univ)

def innerForm (p : SmoothLoop) := interior (localAngular p)
def farForm (p : SmoothLoop) := pull (exteriorDifference p) DiskAngular.normalizedAngular
def differenceForm (p : SmoothLoop) : ThreeForm PairChart := fun z ↦ innerForm p z - farForm p z
def chordDifference (p : SmoothLoop) := pull fromChord (differenceForm p)

/-- A disk diffeomorphism that fixes the exterior moves each point by at most two. -/
theorem motion_bound (p : SmoothLoop) (t : I) (x : E) : ‖p.motion (t,x) - x‖ ≤ 2 := by
  have ho (y : E) (hy : 1 < ‖y‖) : motionAt p t y = y :=
    (motion_closedDisk_exterior p t (by change y ∉ closedBall 0 1; simpa using hy)).self_of_nhds
  by_cases hx : 1 < ‖x‖
  · change ‖motionAt p t x - x‖ ≤ 2
    simp [ho x hx]
  · have hm : ‖motionAt p t x‖ ≤ 1 := by
      by_contra! hh
      have he := (eval_injective (p.path t).val.1.val)
      rw [← motionAt_eq p t] at he
      exact hx ((he (ho _ hh)) ▸ hh)
    exact (norm_sub_le _ _).trans (by change ‖motionAt p t x‖ + ‖x‖ ≤ 2; linarith)

theorem exterior_ne_of_long (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hr : 4 < ‖z.2.2-z.2.1‖) : exteriorDifference p z ≠ 0 := by
  let t : I := ⟨z.1.2,hq.2⟩
  let u (x : E) := z.1.1 • (p.motion (t,x) - x)
  have hu (x : E) : ‖u x‖ ≤ 2 := by
    rw [show ‖u x‖ = |z.1.1| * ‖p.motion (t,x) - x‖ from norm_smul ..,abs_of_nonneg hq.1.1]
    calc
      _ ≤ 1 * 2 := mul_le_mul hq.1.2 (motion_bound p t x) (norm_nonneg _) zero_le_one
      _ = 2 := one_mul _
  intro he
  change (z.2.2 + u z.2.2) - (z.2.1 + u z.2.1) = 0 at he
  have he' : z.2.2 - z.2.1 = u z.2.1 - u z.2.2 := by abel_nf at he ⊢; linear_combination (norm := abel) he
  rw [he'] at hr
  linarith [norm_sub_le (u z.2.1) (u z.2.2),hu z.2.1,hu z.2.2]

theorem smooth_exteriorDifference (p : SmoothLoop) : ContDiff ℝ ∞ (exteriorDifference p) := by
  unfold exteriorDifference
  dsimp only
  have := p.smooth_motion
  fun_prop

theorem smooth_inner (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hne : z.2.1 ≠ z.2.2) :
    ContDiffAt ℝ ∞ (innerForm p) z := by
  apply smoothAt_pull (f := pairPolar) _ (smoothAt_pairPolar hne)
  exact smooth_localAngular p hq (by change NormedSpace.normalize _ ≠ 0; simpa using (sub_ne_zero.mpr hne.symm))

theorem difference_smooth_closed (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hr : 4 < ‖z.2.2 - z.2.1‖) :
    ContDiffAt ℝ ∞ (differenceForm p) z ∧ extDeriv (differenceForm p) z = 0 := by
  have hn : z.2.1 ≠ z.2.2 := by intro he; norm_num [he] at hr
  have hi := smooth_inner p hq hn
  have hv := exterior_ne_of_long p hq hr
  have he := smoothAt_pull (smooth_normalizedAngular hv) (smooth_exteriorDifference p).contDiffAt
  exact ⟨hi.sub he,closed_sub (hi.differentiableAt (by simp)) (he.differentiableAt (by simp))
    (closed_interior_localAngular p z hq hn)
    (closed_pull (smooth_exteriorDifference p).contDiffAt (smooth_normalizedAngular hv)
      (DiskAngular.extDeriv_normalizedAngular hv))⟩

theorem chord_smooth_closed (p : SmoothLoop) {z : ChordChart} (hq : z.1.1 ∈ square)
    (hr : 4 < ‖z.1.2‖) : ContDiffAt ℝ ∞ (chordDifference p) z ∧ extDeriv (chordDifference p) z = 0 := by
  obtain ⟨hs,hd⟩ := difference_smooth_closed p (z := fromChord z) hq (by simpa [fromChord] using hr)
  exact ⟨smoothAt_pull hs smooth_fromChord.contDiffAt,closed_pull smooth_fromChord.contDiffAt hs hd⟩

theorem difference_far (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hn : z.2.1 ≠ z.2.2) (hf : 1 + ‖z.2.2-z.2.1‖ < ‖z.2.1‖) : differenceForm p z = 0 := by
  apply sub_eq_zero.mpr
  apply exterior_agreement_far_midpoint p hq hn
  let v := (1/2 : ℝ) • (z.2.2-z.2.1)
  have he : ‖z.2.1‖ ≤ ‖z.2.1+v‖ + ‖v‖ := by simpa using norm_sub_le (z.2.1+v) v
  have hv : ‖v‖ = ‖z.2.2-z.2.1‖ / 2 := by simp [v,norm_smul]; ring
  change 1 + _ < ‖z.2.1+v‖
  linarith

theorem chord_far (p : SmoothLoop) {z : ChordChart} (hq : z.1.1 ∈ square)
    (hn : z.1.2 ≠ 0) (hf : 1 + ‖z.1.2‖ < ‖z.2‖) : chordDifference p z = 0 := by
  have h := difference_far p (z := fromChord z) hq (by simpa [fromChord] using hn)
    (by simpa [fromChord] using hf)
  change (differenceForm p (fromChord z)).compContinuousLinearMap _ = _
  rw [h]
  ext1
  rfl

end
end Submission.Obl.Configuration__existsClutchingPropagator
