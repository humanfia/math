import Submission.Lib.DiskMeridians

namespace Submission.Lib.BraidSaddleMoves

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure Submission.Lib.DiskMeridians

theorem coordinates (x y z : ℝ) : mkR3 x y z = WithLp.toLp 2
    (fun i : Fin 3 => if i.val=0 then x else if i.val=1 then y else z) := rfl

theorem crossing_coordinates (k : ℕ) (t : ℝ) (p : ℕ) : crossingPoint k t p =
    (let z : ℂ := (t:ℂ) + ((t*(1-t):ℝ):ℂ)*Complex.I
     if p=k then (p:ℂ)+z else if p=k+1 then (p:ℂ)-z else p) := rfl

end Submission.Lib.BraidSaddleMoves
