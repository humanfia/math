-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/PhysicalSaddle.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleReading/PhysicalSaddle.lean.
-- From this LOT tree, o011/x0019, PhysicalSaddle.lean at ae59e0d (x0085).
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.GermFiber
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleCircle
import Submission.Lib.BraidSaddleMoves.SaddleWindow

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm

open Function Set Filter Topology LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.BraidSaddleMoves.SaddleBox (clock clock_strictMono)
open Submission.Lib.DiskMeridians Submission.Lib.BraidBands
open Submission.Lib.RibbonPresentation Submission.Lib.ClosedBraidTrace Submission.Lib.RibbonBoundary
open Submission.Obl.Piccirillo__halfTwistOfBranchMeridian (parabolicPoint)
open SaddleSites (FiberChart periodicLoop periodic_saddle_movie)
open scoped unitInterval
noncomputable section

def throughWindow (q : ℝ) : Path (clock (-q)) (clock q) where
  toFun t := clock (slope q t)
  continuous_toFun := by unfold clock slope; fun_prop
  source' := by simp [slope]
  target' := by norm_num [slope]

def aroundWindow (q : ℝ) : Path (clock q) (clock (-q) + 1) where
  toFun := fun t => (1-(t:ℝ))*clock q + t*(clock (-q)+1)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem throughWindow_strictMono {q : ℝ} (hq : 0 < q) : StrictMono (throughWindow q) :=
  clock_strictMono.comp ((slope_strictMono hq).comp (Subtype.strictMono_coe _))

theorem aroundWindow_strictMono (q : ℝ) : StrictMono (aroundWindow q) := by
  have small : clock q < 1/4 := by
    unfold clock
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith [Real.arctan_lt_pi_div_two q]
  have large : -1/4 < clock (-q) := by
    unfold clock
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith [Real.neg_pi_div_two_lt_arctan (-q)]
  intro a b hab
  have gain : 0 < (clock (-q)+1-clock q)*((b:ℝ)-a) :=
    mul_pos (by linarith) (sub_pos.mpr hab)
  change (1-(a:ℝ))*clock q + a*(clock (-q)+1) < (1-(b:ℝ))*clock q + b*(clock (-q)+1)
  linarith only [gain]

/-- This condition concerns only the previously braided exterior set. -/
def DiskClear (q : ℝ) (C : Set R3) : Prop :=
  ∀ h ∈ Icc 0 1, ∀ z : ℂ, mkR3 z.re (z.re*slope q h) z.im ∈ C → 1 < ‖flat q h z‖

theorem admissible_windows {C O : Set R3} (hc : IsClosed C) (away : center ∉ C) (ho : O ∈ 𝓝 center) :
    ∀ᶠ q in 𝓝[>] (0:ℝ), q ∈ Ioo 0 (1/3:ℝ) ∧ DiskClear q C ∧
      ∀ i j, point q i j '' Icc 0 1 ⊆ O := by
  filter_upwards [exterior_clear hc away,small_window ho] with q disk small
  exact ⟨small.1,disk,small.2⟩

def projectFiber (ε : ℝ) (p : R3) := physicalFiber ε (projectiveTurn.H 1 p)

def inner (q ε : ℝ) (switch : Bool) (t : I) : Set ℂ :=
  range (fun i : Bool => projectFiber ε (point q i (if switch then !i else i) t))

private theorem point_read {q ε : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (he : 0 < ε) (t : I) (i j : Bool) :
    (physicalChart q ε hq.1 he).move 1 t (projectFiber ε (point q i j t)) = flat q t (cart (point q i j t)) := by
  apply physical_read
  · change 0 ≤ xCoord q i t
    exact div_nonneg (by norm_num) (den_pos ⟨hq.1,by linarith [hq.2]⟩ t.2 i).le
  · rfl

private theorem inner_read {q ε : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (he : 0 < ε) (sw : Bool) (t : I) :
    (physicalChart q ε hq.1 he).move 1 t '' inner q ε sw t =
      (if sw then {parabolicPoint t,-parabolicPoint t} else {1,-1}) := by
  rw [inner,← range_comp]
  have rb (f : Bool → ℂ) : range f = {f true,f false} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; cases i <;> simp
    · rintro (rfl|rfl)
      · exact ⟨true,rfl⟩
      · exact ⟨false,rfl⟩
  rw [rb]
  cases sw
  · simp [point_read hq he,(read_resolutions hq t.2 _).1,sign]
  · have pos : flat q t (cart (point q true false t)) = parabolicPoint t := by
      simpa [sign] using (read_resolutions hq t.2 true).2
    have neg : flat q t (cart (point q false true t)) = -parabolicPoint t := by
      simpa [sign] using (read_resolutions hq t.2 false).2
    simp [point_read hq he,pos,neg]

/-- Actual periodic configurations of the two resolved links are enough:
inside the physical window their point sets consist of the same exterior
and the two explicit straight chords. The ambient disk compression may be
any positive common factor satisfying the raw link bounds. -/
theorem physical_saddle_movie {q ε : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (he : 0 < ε)
    {C : Set R3} (clear : DiskClear q C) (E : I → Set R3)
    (ext : ∀ t, ∀ p ∈ E t, p ∈ C ∧ 0 ≤ p 0 ∧ p 1 = p 0*slope q t)
    {m : ℕ} (F G : C(ℝ,Conf (m+2))) (pf : Periodic F 1) (pg : Periodic G 1)
    (agree : ∀ t, F (aroundWindow q t) = G (aroundWindow q t))
    (sm : ∀ t, ((F (throughWindow q t)).val : Set ℂ) = inner q ε false t ∪ projectFiber ε '' E t)
    (sw : ∀ t, ((G (throughWindow q t)).val : Set ℂ) = inner q ε true t ∪ projectFiber ε '' E t)
    (hf : ∀ u, ∀ z ∈ ((F u).val : Set ℂ), ‖z‖ < 1)
    (hg : ∀ u, ∀ z ∈ ((G u).val : Set ℂ), ‖z‖ < 1) :
    ∃ (w : List ℤ) (B : Band), WordValid (m+2) w ∧ B.Valid (m+2) ∧
      Movie ⟨m+2,w⟩ ⟨m+2,B.word++w⟩ 1 ∧
      LinkIsotopic (component (periodicLoop F pf)) (Submission.Lib.OrientedBraidClosure.component ⟨m+2,w⟩) ∧
      LinkIsotopic (component (periodicLoop G pg)) (Submission.Lib.OrientedBraidClosure.component ⟨m+2,B.word++w⟩) := by
  let D := physicalChart q ε hq.1 he
  let S (t : I) := D.move 1 t '' (projectFiber ε '' E t)
  have gap (t : I) : ∀ z ∈ S t, 1 < ‖z‖ := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    obtain ⟨inc,pos,yy⟩ := ext t p hp
    change 1 < ‖(physicalChart q ε hq.1 he).move 1 t (physicalFiber ε (projectiveTurn.H 1 p))‖
    rw [physical_read hq.1 he t p pos yy]
    apply clear t t.2 (cart p)
    have coord : mkR3 (cart p).re ((cart p).re * slope q t) (cart p).im = p := by
      apply Submission.Lib.BraidSaddleMoves.SaddleBox.mk_ext
      · rfl
      · exact yy.symm
      · rfl
    rwa [coord]
  apply periodic_saddle_movie F G pf pg (throughWindow q) (aroundWindow q) agree false D S gap _ _ hf hg
  · intro t
    rw [sm,image_union]
    change (physicalChart q ε hq.1 he).move 1 t '' _ ∪ S t = _
    rw [inner_read hq he]
    ext z; simp; tauto
  · intro t
    rw [sw,image_union]
    change (physicalChart q ε hq.1 he).move 1 t '' _ ∪ S t = _
    rw [inner_read hq he]
    change {parabolicPoint t,-parabolicPoint t} ∪ S t = insert (parabolicPoint t) (insert (-parabolicPoint t) (S t))
    ext z; simp; tauto

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm
