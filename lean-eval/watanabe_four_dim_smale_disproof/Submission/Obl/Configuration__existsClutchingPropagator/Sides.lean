import Submission.Obl.Configuration__existsClutchingPropagator.Glue

namespace Submission.Obl.Configuration__existsClutchingPropagator

open Submission.Lib TetrahedronIntegral Set Filter Topology
open scoped ContDiff unitInterval

noncomputable section

abbrev SideChart := ℝ × E × E

structure Seam (p : SmoothLoop) where
  side : ℝ → Base
  chart : ℝ × E → E
  smooth : ContDiff ℝ ∞ side
  mem : ∀ t ∈ Icc 0 1, side t ∈ square
  trace : SideTrace (localAngular p) side chart
  chord : ∀ (t : ℝ) (x y : E), exteriorDifference p (side t,x,y) = chart (t,y) - chart (t,x)

def insertSide {p : SmoothLoop} (S : Seam p) (w : SideChart) : PairChart := (S.side w.1,w.2)
theorem smooth_insertSide {p : SmoothLoop} (S : Seam p) : ContDiff ℝ ∞ (insertSide S) :=
  (S.smooth.comp contDiff_fst).prodMk contDiff_snd

def bottomSeam (p : SmoothLoop) : Seam p where
  side t := (0,t)
  chart := Prod.snd
  smooth := by fun_prop
  mem := fun _ ht ↦ ⟨⟨le_rfl,zero_le_one⟩,ht⟩
  trace := bottom_localAngular p
  chord := by simp [exteriorDifference]

def topSeam (p : SmoothLoop) : Seam p where
  side t := (1,t)
  chart := p.motion
  smooth := by fun_prop
  mem := fun _ ht ↦ ⟨⟨zero_le_one,le_rfl⟩,ht⟩
  trace := top_localAngular p
  chord := by simp [exteriorDifference]

def basedSeam (p : SmoothLoop) (t : I) (ht : p.path t = FramedDisk.basepoint 4) : Seam p where
  side s := (s,t)
  chart := Prod.snd
  smooth := by fun_prop
  mem := fun _ hs ↦ ⟨hs,t.property⟩
  trace := basedSide_localAngular p ht
  chord := by
    intro s x y
    have he : ∀ x, p.motion (t,x) = x := congrFun (motion_at_based_time p ht)
    simp [exteriorDifference,he]

theorem difference_trace {p : SmoothLoop} (S : Seam p) {w : SideChart}
    (ht : w.1 ∈ Icc 0 1) (hne : w.2.1 ≠ w.2.2) :
    pull (insertSide S) (differenceForm p) w = 0 := by
  unfold differenceForm
  rw [pull_sub]
  apply sub_eq_zero.mpr
  have he : exteriorDifference p ∘ insertSide S =
      fun z : SideChart ↦ S.chart (z.1,z.2.2) - S.chart (z.1,z.2.1) :=
    funext fun z ↦ S.chord z.1 z.2.1 z.2.2
  change _ = pull (insertSide S) (pull (exteriorDifference p) DiskAngular.normalizedAngular) w
  rw [pull_compose _ ((smooth_insertSide S).differentiable (by simp) _)
    ((smooth_exteriorDifference p).differentiable (by simp) _),he]
  exact S.trace w ht hne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem pull_chord_on_side {p : SmoothLoop} (S : Seam p)
    {f : X → ChordChart} {τ : X → ℝ} {x : X}
    (hf : DifferentiableAt ℝ f x) (hτ : DifferentiableAt ℝ τ x)
    (hbase : ∀ y, (f y).1.1 = S.side (τ y)) (ht : τ x ∈ Icc 0 1) (hn : (f x).1.2 ≠ 0) :
    pull f (chordDifference p) x = 0 := by
  let g (y : X) : SideChart := (τ y,(fromChord (f y)).2)
  have hg : DifferentiableAt ℝ g x := hτ.prodMk
    (((smooth_fromChord.differentiable (by simp) _).comp x hf).snd)
  have he : fromChord ∘ f = insertSide S ∘ g := funext fun y ↦ Prod.ext (hbase y) rfl
  change pull f (pull fromChord (differenceForm p)) x = _
  rw [pull_compose _ hf (smooth_fromChord.differentiable (by simp) _),he,
    ← pull_compose _ hg ((smooth_insertSide S).differentiable (by simp) _)]
  have hne : (g x).2.1 ≠ (g x).2.2 := by simpa [g,fromChord] using hn
  change (pull (insertSide S) (differenceForm p) (g x)).compContinuousLinearMap _ = _
  rw [difference_trace S ht hne]
  ext1; rfl

theorem pull_correction_on_side {p : SmoothLoop} (S : Seam p)
    {f : X → ChordChart} {τ : X → ℝ} {x : X}
    (hf : DifferentiableAt ℝ f x) (hτ : DifferentiableAt ℝ τ x)
    (hbase : ∀ y, (f y).1.1 = S.side (τ y)) (ht : τ x ∈ Icc 0 1) (hn : (f x).1.2 ≠ 0) :
    pull f (correction p) x = 0 := by
  have hq : (f x).1.1 ∈ square := (hbase x) ▸ S.mem _ ht
  by_cases h : ‖(f x).1.2‖ < 7
  · change (correction p (f x)).compContinuousLinearMap _ = _
    rw [correction_short p hq h]
    ext1; rfl
  have hr : 4 < ‖(f x).1.2‖ := by linarith
  unfold correction
  rw [pull_smul,pull_sub,pull_chord_on_side S hf hτ hbase ht hn]
  have hm : pull f (moved p) x = 0 := by
    apply pull_transport_zero (smooth_complement _) (smooth_radial _) (fun b ↦ source_smooth p hq hr)
    intro a hk
    let F := sample (complement shiftBump) (radial scaleBump) a
    have hF : DifferentiableAt ℝ F (f x) :=
      ((smoothAt_sample (smooth_complement _).contDiffAt (smooth_radial _).contDiffAt hk a).comp
        (f x) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    rw [pull_compose _ hf hF]
    change pull (F ∘ f) (fun z : ChordChart ↦ supportBump z.2 • chordDifference p z) x = _
    rw [pull_smul,pull_chord_on_side S (hF.comp x hf) hτ (fun y ↦ hbase y) ht hn,smul_zero]
  rw [hm,sub_self,smul_zero]

end
end Submission.Obl.Configuration__existsClutchingPropagator
