-- From o045, branch x0112 at 1ed384f, Submission/Obl/Piccirillo__matchSplitRims/RemoteCaps.lean.
import Submission.Obl.Piccirillo__roundUnusedRectangles.CapFamilies

namespace Submission.Obl.Piccirillo__roundUnusedRectangles

open Function Set LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Lib.OrientedBraidClosure Lib.RibbonBoundary Lib.RibbonSurface
open Piccirillo__existsCollaredSliceDisk
open scoped ContDiff Topology

private noncomputable def reflection : Bool → Plane →L[ℝ] Plane
  | false => ContinuousLinearMap.id _ _
  | true => (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

private theorem reflection_sq (b : Bool) (p : Plane) : reflection b (reflection b p) = p := by
  cases b <;> simp [reflection]

private theorem reflection_disk (b : Bool) {p : Plane} : reflection b p ∈ disk2 ↔ p ∈ disk2 := by
  cases b <;> simp [reflection, disk2]

private theorem reflection_unit (b : Bool) (s : ℝ) :
    reflection b (unitCircle s) = unitCircle (if b then -s else s) := by
  cases b <;> simp [reflection,unitCircle]

noncomputable def Cap.orient (C : Cap) (b : Bool) : Cap where
  map := C.map ∘ reflection b
  smooth := C.smooth.comp (reflection b).contDiff
  inj := C.inj.comp (LeftInverse.injective (reflection_sq b)).injOn (fun _ hp => (reflection_disk b).mpr hp)
  immersion x hx := by
    rw [fderiv_comp _ (C.smooth.differentiable (by simp) _) (reflection b).differentiableAt,
      (reflection b).fderiv]
    exact (C.immersion _ ((reflection_disk b).mpr hx)).comp (LeftInverse.injective (reflection_sq b))

theorem Cap.orient_disk (C : Cap) (b : Bool) : (C.orient b).disk = C.disk := by
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨reflection b p,(reflection_disk b).mpr hp,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨reflection b p,(reflection_disk b).mpr hp,congrArg C.map (reflection_sq b p)⟩

theorem Cap.orient_loop (C : Cap) (b : Bool) (t : ℝ) :
    (C.orient b).loop t = C.loop (if b then -t else t) := congrArg C.map (reflection_unit b t)

noncomputable def roundCap (a : ℝ) : Cap := by
  let f := fun p : Plane => mkR3 a p.1 p.2
  let g := fun z : R3 => (z 1,z 2)
  have hgf : LeftInverse g f := fun _ => rfl
  have hf : ContDiff ℝ ∞ f := by
    refine (contDiff_piLp _).mpr (fun i => ?_)
    fin_cases i
    · exact contDiff_const
    · exact contDiff_fst
    · exact contDiff_snd
  exact ⟨f,hf,hgf.injective.injOn, fun x _ =>
    (Piccirillo__sliceOfTraceEmbedding.regularAt_of_leftInverse (g := g) hf.contDiffAt
      (by dsimp [g]; fun_prop) (Filter.Eventually.of_forall hgf)).inj⟩

theorem roundCap_first {a : ℝ} {p : R3} (hp : p ∈ (roundCap a).disk) : p 0 = a := by
  obtain ⟨_,_,rfl⟩ := hp
  rfl

end Submission.Obl.Piccirillo__roundUnusedRectangles
