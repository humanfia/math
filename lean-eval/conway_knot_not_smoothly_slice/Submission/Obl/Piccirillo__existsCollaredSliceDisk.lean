import Mathlib
import ChallengeDeps
import Submission.Lib.KnotTrace
import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Vertical
import Submission.Obl.Piccirillo__existsCollaredSliceDisk.ExtendAngle

open LeanEval.KnotTheory Submission.Lib.KnotTrace Set Function Filter
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open scoped Topology ContDiff

/-- Straighten a transverse slicing disk and identify its boundary parametrization
with the prescribed attaching core on a two-sided collar. -/
theorem Submission.Piccirillo.existsCollaredSliceDisk : ∀ (J : LeanEval.KnotTheory.Knot) (tube : Submission.Lib.KnotTrace.Plane × Submission.Lib.KnotTrace.Plane → LeanEval.KnotTheory.R3), Submission.Lib.KnotTrace.IsZeroFraming J tube → Submission.Lib.KnotTrace.TransverseSliceDisk J → ∃ D : Submission.Lib.KnotTrace.TransverseSliceDisk J, ∀ u ∈ LeanEval.KnotTheory.circle1, Filter.EventuallyEq (nhds u) D.disk (fun p => Submission.Lib.KnotTrace.attach tube (p, 0)) := by
  intro J tube zf D
  obtain ⟨A,ha⟩ := disk_with_radial_height D
  obtain ⟨B,hb⟩ := vertical_collar A ha
  obtain ⟨f,e,fs,ee,fd,fp,matchf⟩ := boundary_lift B zf
  obtain ⟨H,Hr,Hi,Hrad,Hext⟩ := extend_angle fs ee fd fp
  have Hs : ContDiff ℝ ∞ H := contDiff_iff_contDiffAt.mpr fun p => (Hr p).smooth
  have Hd : MapsTo H disk2 disk2 := fun p hp => mem_disk.mpr ((Hrad p).trans_le (mem_disk.mp hp))
  have Hc (p : Plane) : H p ∈ circle1 ↔ p ∈ circle1 := by rw [mem_circle,mem_circle,Hrad]
  let d := B.disk ∘ H
  have germ (u : Plane) (hu : u ∈ circle1) :
      d =ᶠ[𝓝 u] fun p => attach tube (p,0) := by
    have hv := (hb _ ((Hc u).mpr hu)).comp_tendsto (Hs.continuous.continuousAt (x := u))
    have hlarge : (2:ℝ)/3 < radius u := by rw [mem_circle.mp hu]; norm_num
    filter_upwards [hv, continuousAt_const.eventually_lt radius_cont.continuousAt hlarge] with x hx hxr
    have hr : 0 < radius x := by linarith
    have dir : direction x = unitVec (angleOf x) := by
      simpa only [polar_angle] using direction_polar hr (angleOf x)
    have hdirection : direction (H x) = unitVec (f (angleOf x)) := by
      rw [Hext x hxr.le,direction_polar hr]
    change B.disk (H x) = ((B.disk (direction (H x))).1,1-radius (H x)) at hx
    change B.disk (H x) = _
    rw [hx,hdirection,matchf,Hrad]
    change (tube (direction (unitVec (angleOf x)),0),1-radius x) = (tube (direction x,0),1-radius x)
    rw [dir]
    simp [direction,radius_unit]
  have bound (u : Plane) (hu : u ∈ circle1) : (d u).1 = tube (u,0) := by
    have heq := congrArg Prod.fst (germ u hu).self_of_nhds
    simpa [attach,mem_circle.mp hu] using heq
  refine ⟨{
    disk := d
    smooth := B.smooth.comp Hs
    injOn := B.injOn.comp Hi.injOn Hd
    height_nonneg := fun p hp => B.height_nonneg _ (Hd hp)
    height_zero := fun p hp => (B.height_zero _ (Hd hp)).trans (Hc p)
    immersion := fun p hp => ((RegularAt.mk B.smooth.contDiffAt (B.immersion _ (Hd hp))).comp (Hr p)).inj
    boundary := (show EqOn (fun u => (d u).1) (fun u => tube (u,0)) circle1 from fun u hu => bound u hu).image_eq.trans zf.2.2.2.1
    transverse := fun u hu => transverse_of_radial_height hu ((germ u hu).fun_comp Prod.snd)
    }, germ⟩
