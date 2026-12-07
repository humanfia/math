-- Adapted from o003/x0014, 56d732a, Submission/Obl/Disk__nontrivialFundamentalGroup/ClutchedComparison.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyExtension
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.SmoothHomotopy

/-! # A normalized cylinder for any two representatives of the same class -/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.ClutchedComparison

open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison

theorem cylinder_of_loopClass {p q : SmoothLoop} (h : p.loopClass = q.loopClass)
    (u : Propagator p) (v : Propagator q) :
    ∃ H : ClutchingCylinder.SmoothFamily p q, Nonempty (ClutchingCylinder.Extension H u v) := by
  obtain ⟨H⟩ := SmoothHomotopy.of_loopClass h
  exact ⟨H,FamilyExtension.exists_extension H u v⟩

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.ClutchedComparison
