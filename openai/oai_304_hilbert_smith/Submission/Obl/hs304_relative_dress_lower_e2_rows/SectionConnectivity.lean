/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/SectionConnectivity.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Submission.Obl.hs304_relative_dress_lower_e2_rows.Sections

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open ContinuousMap

noncomputable section

variable {X Y E B A : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace A]

/-- Path connectivity is preserved by a specified homotopy equivalence. -/
theorem pathConnectedSpace_of_homotopyEquiv (e : X ≃ₕ Y) [PathConnectedSpace Y] :
    PathConnectedSpace X := by
  obtain ⟨H⟩ := e.left_inv
  refine ⟨?_, ?_⟩
  · exact ⟨e.invFun (Classical.choice (inferInstance : Nonempty Y))⟩
  · intro x x'
    exact (Joined.symm ⟨H.evalAt x⟩).trans
      (((PathConnectedSpace.joined (e x) (e x')).map e.invFun.continuous).trans
        ⟨H.evalAt x'⟩)

/-- In a path-connected base, path connectivity of one strict fiber
propagates to every strict fiber of a Hurewicz fibration. -/
theorem fiber_pathConnectedSpace {p : C(E, B)} (hp : HasFullHLP p) (b b' : B)
    [PathConnectedSpace B] [PathConnectedSpace (Fiber p b)] :
    PathConnectedSpace (Fiber p b') :=
  pathConnectedSpace_of_homotopyEquiv
    (hp.pathLifting.fiberHomotopyEquiv (PathConnectedSpace.somePath b b')).symm

/-- Lift spaces over a contractible source are path connected when the
base is path connected and one strict fiber is path connected. -/
theorem section_pathConnectedSpace [LocallyCompactSpace A] {p : C(E, B)}
    (hp : HasFullHLP p) (b : B) [PathConnectedSpace B] [PathConnectedSpace (Fiber p b)]
    (σ : C(A, B)) (a₀ : A)
    (h : (ContinuousMap.id A).Homotopy (ContinuousMap.const A a₀)) :
    PathConnectedSpace (SectionSpace p σ) := by
  letI := fiber_pathConnectedSpace hp b (σ a₀)
  exact pathConnectedSpace_of_homotopyEquiv (sectionFiberHomotopyEquiv hp σ a₀ h)

end

end Submission.Obl.hs304_relative_dress_lower_e2_rows
