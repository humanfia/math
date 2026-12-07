import Mathlib
import ChallengeDeps
import Submission.Lib.KnotTrace
import Submission.Lib.Bidisk
import Submission.Lib.SliceHandle
import Submission.Obl.Piccirillo__bidiskFillingOfZeroFraming
import Submission.Obl.Piccirillo__normalSectionOfZeroFraming.Linearization

namespace Submission.Obl.Piccirillo__normalSectionOfZeroFraming

open LeanEval.KnotTheory Submission.Lib.KnotTrace Set Function Topology
open ContinuousLinearMap
open scoped ContinuousMap

/-- Injectivity of the full attachment derivative separates its base and fiber columns. -/
private theorem boundary_velocity_transverse {J : Knot} {tube : Plane × Plane → R3}
    (hz : IsZeroFraming J tube) (D : TransverseSliceDisk J) {u : Plane} (hu : u ∈ circle1)
    (hd : Filter.EventuallyEq (nhds u) D.disk (fun p => attach tube (p,0))) :
    (fderiv ℝ (fun w : Plane => attach tube (u,w)) 0) (1,0) ∉ Set.range (fderiv ℝ D.disk u) := by
  let collar : Set (Plane × Plane) := {z | 1/2 < radius z.1 ∧ radius z.1 < 2 ∧ radius z.2 < 2}
  have ho : IsOpen collar :=
    (isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) (radius_continuous.comp continuous_fst)).inter
      ((isOpen_lt (radius_continuous.comp continuous_fst) (continuous_const (y := (2 : ℝ)))).inter
        (isOpen_lt (radius_continuous.comp continuous_snd) (continuous_const (y := (2 : ℝ)))))
  have hm : (u, (0 : Plane)) ∈ collar := by
    change 1/2 < radius u ∧ radius u < 2 ∧ radius 0 < 2
    rw [(mem_circle u).mp hu, radius_zero]
    norm_num
  have da := ((hz.1.contDiffAt (ho.mem_nhds hm)).differentiableAt (by decide)).hasFDerivAt
  have base := da.comp u (f := fun p => (p,(0 : Plane)))
    ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (0 : Plane) u))
  have fiber := da.comp (0 : Plane) (f := fun w => (u,w))
    ((hasFDerivAt_const u (0 : Plane)).prodMk (hasFDerivAt_id _))
  rintro ⟨x,hx⟩
  rw [hd.fderiv_eq (𝕜 := ℝ),
    show fderiv ℝ (fun p => attach tube (p,0)) u = _ from base.fderiv,
    show fderiv ℝ (fun w => attach tube (u,w)) 0 = _ from fiber.fderiv] at hx
  have he := hz.2.2.1 _ hm (a₁ := (x,0)) (a₂ := (0,(1,0))) (by simpa using hx)
  have impossible := congrArg (fun y : Plane × Plane => y.2.1) he
  norm_num at impossible

end Submission.Obl.Piccirillo__normalSectionOfZeroFraming

open LeanEval.KnotTheory Submission.Lib.KnotTrace ContinuousLinearMap
open Submission.Obl.Piccirillo__normalSectionOfZeroFraming in
theorem Submission.Piccirillo.normalSectionOfZeroFraming : ∀ (J : LeanEval.KnotTheory.Knot) (tube : Submission.Lib.KnotTrace.Plane × Submission.Lib.KnotTrace.Plane → LeanEval.KnotTheory.R3) (D : Submission.Lib.KnotTrace.TransverseSliceDisk J), Submission.Lib.KnotTrace.IsZeroFraming J tube → (∀ u ∈ LeanEval.KnotTheory.circle1, Filter.EventuallyEq (nhds u) D.disk (fun p => Submission.Lib.KnotTrace.attach tube (p, 0))) → ∃ s : Submission.Lib.KnotTrace.Plane → Submission.Lib.KnotTrace.FourSpace, ContinuousOn s LeanEval.KnotTheory.disk2 ∧ (∀ p ∈ LeanEval.KnotTheory.disk2, s p ∉ Set.range (fderiv ℝ D.disk p)) ∧ ∀ u ∈ LeanEval.KnotTheory.circle1, s u = (fderiv ℝ (fun w : Submission.Lib.KnotTrace.Plane => Submission.Lib.KnotTrace.attach tube (u, w)) 0) (1, 0) := by
  intro J tube D hz collar
  obtain ⟨W, hW, hWb, fill⟩ := Submission.Piccirillo.bidiskFillingOfZeroFraming J tube D.disk
    hz D.smooth.continuous.continuousOn (fun u hu => (collar u hu).self_of_nhds)
    (fun p hp hi => lt_of_le_of_ne (D.height_nonneg p hp) (Ne.symm (mt (D.height_zero p hp).mp hi)))
  obtain ⟨N, _, hN⟩ := Submission.Lib.SliceHandle.slice_disk_frame D
  let A := fderiv ℝ D.disk
  let C (p : Plane) := (A p).coprod (N p)
  have cA : ContDiff ℝ (⊤ : ℕ∞) A := D.smooth.fderiv_right (by decide)
  have smoothC (p : Plane) (hp : p ∈ disk2) : ContDiffAt ℝ (⊤ : ℕ∞) C p :=
    (cA.contDiffAt.clm_comp (contDiffAt_const (c := fst ℝ Plane Plane))).add
      ((hN p hp).1.clm_comp (contDiffAt_const (c := snd ℝ Plane Plane)))
  have inv (p : Plane) (hp : p ∈ disk2) : (C p).IsInvertible :=
    frame_invertible (hN p hp).2.2.1
  let coords (p : Plane) := (C p).inverse (W (0,p))
  have velocity : ContinuousOn (fun p => W (0,p)) disk2 :=
    hW.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hp => ⟨⟨le_rfl,by norm_num⟩,hp⟩)
  have cc : ContinuousOn coords disk2 := fun p hp =>
    (((inv p hp).contDiffAt_map_inverse.comp p (smoothC p hp)).continuousAt.continuousWithinAt).clm_apply
      (velocity p hp)
  have transv (u : Plane) (hu : u ∈ circle1) : W (0,u) ∉ Set.range (A u) :=
    hWb u hu ▸ boundary_velocity_transverse hz D hu (collar u hu)
  have model := linearizeBidiskDifference D.disk N W
    (D.smooth.of_le (by decide)) D.injOn (fun p hp => (hN p hp).1.continuousAt.continuousWithinAt)
    (fun p hp => (hN p hp).2.2.1) hW transv fill
  have nz (u : Plane) (hu : u ∈ circle1) : (coords u).2 ≠ 0 := by
    intro he
    apply transv u hu
    refine ⟨(coords u).1, ?_⟩
    calc
      A u (coords u).1 = C u ((coords u).1,0) := by simp [C]
      _ = C u (coords u) := congrArg (C u) (Prod.ext rfl he.symm)
      _ = W (0,u) := (inv u (circle_disk hu)).self_apply_inverse _
  obtain ⟨v, hn, hb⟩ := cancel_bidisk_filling cc.snd nz model
  refine ⟨fun p => C p ((coords p).1, v p),
    (show ContinuousOn C disk2 from fun p hp => (smoothC p hp).continuousAt.continuousWithinAt).clm_apply
      (cc.fst.prodMk v.continuous.continuousOn), ?_, ?_⟩
  · intro p hp
    rintro ⟨a, ha⟩
    have h : C p (a,0) = C p ((coords p).1,v p) := by simpa [C, A] using ha
    exact hn p (congrArg Prod.snd ((inv p hp).injective h)).symm
  · intro u hu
    change C u ((coords u).1, v u) = _
    rw [hb hu]
    exact ((inv u (circle_disk hu)).self_apply_inverse _).trans (hWb u hu)
