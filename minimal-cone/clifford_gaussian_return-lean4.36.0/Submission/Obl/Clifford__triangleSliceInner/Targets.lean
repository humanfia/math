-- Adapted from LOT o022, x0063 commit 96ecac0, Clifford__angularGaussian/Targets.lean
import Submission.Obl.Clifford__triangleSliceInner.Fields
import Submission.Obl.Clifford__triangleSliceInner.Triple

/-! # Inner interval certificate conditional only on pointwise interior signs -/

open Set
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordSlice
open Submission.Lib.CliffordTriangle
set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Clifford__triangleSliceInner.Road

variable {A : Function2}

def Inside (fs : List Frame) (cs : List Cell) := List.Forall₂ Interior fs cs

theorem targets_of_inside (ha : Triangle.Data A) (hw : Window A)
    {fs : List Frame} {cs : List Cell} (he : edges fs cs) (hi : Inside fs cs) :
    Targets A cs := by
  unfold Inside at hi
  induction hi with
  | nil => simp [Targets]
  | @cons F c fs cs hfront _ ih =>
    simp only [edges,Bool.and_eq_true] at he
    intro q hq
    rcases List.mem_cons.mp hq with hq|hq
    · subst q
      intro r hr hr0 hr1
      exact Frame.target ha hw he.1 hr ⟨hr0.le,hr1.le⟩
        (fun _ hz => interior_bound ha hw hfront hr hr0 hr1 hz)
    · exact ih he.2 q hq

theorem inner_certificate (ha : Triangle.Data A) (hw : Window A)
    (hi : Inside innerFrames inner) : Certificate A 0 (79/200) :=
  first (targets_of_inside ha hw inner_edges hi)

end Submission.Obl.Clifford__triangleSliceInner.Road
