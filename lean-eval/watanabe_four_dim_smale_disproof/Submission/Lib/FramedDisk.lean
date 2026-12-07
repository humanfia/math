import Submission.Lib.FixedDisk
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Disk diffeomorphisms with a path of relative framings

The disk has its Euclidean trivialization. A point of the framed space
specifies a path of invertible matrix fields from this trivialization to
the derivative of a collared disk diffeomorphism. The boundary frame is
fixed throughout the path.

Adapted from: here:o003
The collared displacement subtype is the one used in x0008's
`Submission/Obl/Disk__nontrivialFundamentalGroup/Collar.lean`.
-/

namespace Submission.Lib.FramedDisk

open Submission.Lib.FixedDisk

noncomputable section

/-- The boundary-collared subspace of the fixed-disk displacement space. -/
abbrev Collared (n : ℕ) :=
  {g : FixedDisk.Space n // ∃ r < (1 : ℝ), ∀ x : V n, r < ‖x‖ → g.val x = 0}

/-- Frames in Euclidean coordinates, with the operator norm topology. -/
abbrev Frame (n : ℕ) := {L : V n →L[ℝ] V n // Function.Bijective L}

def standard (n : ℕ) : Frame n := ⟨ContinuousLinearMap.id ℝ _, Function.bijective_id⟩

/-- A collared diffeomorphism equipped with a homotopy of frames, relative
to the disk boundary, from the standard frame to its derivative. -/
abbrev Space (n : ℕ) :=
  {z : Collared n × C(unitInterval × ↥(ball n), Frame n) //
    (∀ x, z.2 (0, x) = standard n) ∧
    (∀ x, (z.2 (1, x)).val = fderiv ℝ (FixedDisk.eval z.1.val) x.val) ∧
    (∀ t x, ‖x.val‖ = 1 → z.2 (t, x) = standard n)}

/-- The identity diffeomorphism with constant standard framing. -/
def basepoint (n : ℕ) : Space n := by
  refine ⟨(⟨FixedDisk.identity n, 0, zero_lt_one, fun _ _ ↦ rfl⟩,
    ContinuousMap.const _ (standard n)), fun _ ↦ rfl, ?_, fun _ _ _ ↦ rfl⟩
  intro x
  have he : FixedDisk.eval (FixedDisk.identity n) = id := funext fun y ↦ add_zero y
  rw [he, fderiv_id]
  rfl

/-- Projection from the framed space to its underlying collared diffeomorphism. -/
def forget (n : ℕ) : C(Space n, Collared n) :=
  ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩

end

end Submission.Lib.FramedDisk
