import Mathlib
import Submission.Lib.FramedDisk
import Submission.Obl.Disk__framingKernelFromSixthHomotopy.Fiber

/-!
# The kernel of forgetting a disk framing

Splitting a six-cube in the loop direction gives a loop of five-cubes.
Each five-cube is a framing of the identity disk. A nullhomotopy of the
projection lifts to a homotopy into this fiber.
-/

namespace Submission.Obl.Disk__framingKernelFromSixthHomotopy

open Submission.Lib.FramedDisk

/-- Splitting the zeroth coordinate respects multiplication: both products
concatenate the second representative followed by the first. -/
noncomputable def splitFrameCube :
    HomotopyGroup.Pi 6 (Frame 4) (standard 4) ≃*
      FundamentalGroup (GenLoop FrameAxes (Frame 4) (standard 4)) GenLoop.const := by
  refine { homotopyGroupEquivFundamentalGroup (0 : Fin 6) with map_mul' := ?_ }
  intro a b
  induction a, b using Quotient.inductionOn₂ with
  | _ p q =>
    simp only [HomotopyGroup.mul_spec (i := (0 : Fin 6)) (p := p) (q := q),
      ← GenLoop.fromLoop_trans_toLoop]
    change FundamentalGroup.fromPath ⟦GenLoop.toLoop 0 _⟧ = _
    rw [GenLoop.to_from]
    rfl

private theorem exists_representative {X : Type*} [TopologicalSpace X] {x : X}
    (a : FundamentalGroup X x) : ∃ p : Path x x,
      FundamentalGroup.fromPath (.mk p) = a := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  exact ⟨p, CategoryTheory.End.ext hp⟩

end Submission.Obl.Disk__framingKernelFromSixthHomotopy

open Submission.Obl.Disk__framingKernelFromSixthHomotopy
open Submission.Lib.FramedDisk

theorem Submission.Disk.framingKernelFromSixthHomotopy : ∃ δ : HomotopyGroup.Pi 6 (Submission.Lib.FramedDisk.Frame 4) (Submission.Lib.FramedDisk.standard 4) →* FundamentalGroup (Submission.Lib.FramedDisk.Space 4) (Submission.Lib.FramedDisk.basepoint 4), δ.range = (FundamentalGroup.map (Submission.Lib.FramedDisk.forget 4) (Submission.Lib.FramedDisk.basepoint 4)).ker := by
  obtain ⟨e, he⟩ := exists_framing_parameters
  let v := verticalMap e he
  let δ := (FundamentalGroup.map v GenLoop.const).comp splitFrameCube.toMonoidHom
  refine ⟨δ, le_antisymm ?_ ?_⟩
  · rintro _ ⟨w, rfl⟩
    change FundamentalGroup.map (forget 4) (basepoint 4)
      (FundamentalGroup.map v GenLoop.const (splitFrameCube w)) = 1
    obtain ⟨p, hp⟩ := exists_representative (splitFrameCube w)
    rw [← hp]
    apply CategoryTheory.End.ext
    change Path.Homotopic.Quotient.mk ((p.map v.continuous).map (forget 4).continuous) =
      Path.Homotopic.Quotient.mk (Path.refl _)
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl))
  · intro a ha
    obtain ⟨p, rfl⟩ := exists_representative a
    have hnull : (p.map (forget 4).continuous).Homotopic (Path.refl _) := by
      apply Path.Homotopic.Quotient.exact
      exact congrArg CategoryTheory.End.asHom (MonoidHom.mem_ker.mp ha)
    obtain ⟨q, hpq, hq⟩ := exists_vertical_representative p hnull.some
    obtain ⟨u, hu⟩ := vertical_path e he q hq
    let z := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk u)
    refine ⟨splitFrameCube.symm z, ?_⟩
    change FundamentalGroup.map v GenLoop.const (splitFrameCube (splitFrameCube.symm z)) = _
    rw [splitFrameCube.apply_symm_apply]
    apply CategoryTheory.End.ext
    change Path.Homotopic.Quotient.mk (u.map (verticalMap e he).continuous) =
      Path.Homotopic.Quotient.mk p
    rw [hu]
    exact Path.Homotopic.Quotient.eq.mpr hpq.symm
