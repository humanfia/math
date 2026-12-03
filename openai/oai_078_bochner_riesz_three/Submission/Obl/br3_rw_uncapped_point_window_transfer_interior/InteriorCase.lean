/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/InteriorCase.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Interior
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.CaseInterfaces

/-!
# The strict interior of the transfer, at the named and literal types

`MI.windowTransfer_interior` proves the transfer for `s + κ < d`. With the case
interfaces (`BoundaryReduction.lean`, `CaseInterfaces.lean`, `FrozenCases.lean`)
this gives the strict-interior case at the literal frozen type, and reduces the
original frozen statement to its exact lower boundary `d = s + κ`.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

/-- The strict interior in the named interface. The high-low input is not used. -/
theorem interiorStatement_holds : InteriorStatement := by
  intro hε hend _ κ γ hκ hγ hR hB s d θ hs hs1 hsd hd hgap hγs hθ
  exact MI.windowTransfer_interior hε hend hκ hγ hR hB hs hs1 hsd hd hgap hγs hθ

/-- The strict interior at the literal frozen type. -/
theorem rawInteriorCase_holds : RawCaseStatement (fun κ s d => s + κ < d) :=
  interiorStatement_iff_rawCase.mp interiorStatement_holds

/-- The original frozen statement follows from its exact lower boundary. -/
theorem mainStatement_of_boundary (hb : BoundaryStatement) : MainStatement :=
  mainStatement_of_interior_and_boundary interiorStatement_holds hb

/-- The literal original type follows from the literal lower-boundary case. -/
theorem rawMainStatement_of_rawBoundary
    (hb : RawCaseStatement (fun κ s d => s + κ = d)) :
    RawCaseStatement (fun κ s d => s + κ ≤ d) :=
  rawMainStatement_of_interior_and_boundary rawInteriorCase_holds hb

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
