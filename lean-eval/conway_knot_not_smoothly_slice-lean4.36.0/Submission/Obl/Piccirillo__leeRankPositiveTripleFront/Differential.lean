import Submission.Obl.Piccirillo__leeRankCancelFront.LinkComplex

namespace Submission.Obl.Piccirillo__leeRankPositiveTripleFront

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open Submission.Obl.Piccirillo__leeRankCrossingSmoothing
open scoped Classical

noncomputable section
attribute [local instance] smoothCircleFintype

/-- The three differential properties that descend to a vertical face. -/
structure DifferentialLaws (d : Diagram) : Prop where
  sq : fullDifferential d * fullDifferential d = 0
  degrees : ∀ (a z : Enhancement d), coefficient a z ≠ 0 →
    homDegree z = homDegree a + 1 ∧ quantumDegree a ≤ quantumDegree z

theorem edge_of_coeff {d : Diagram} {a z : Enhancement d} (h : coefficient a z ≠ 0) :
    ∃ j, cubeEdge j a.1 z.1 ∧ saddleLabels j a z :=
  Piccirillo__leeRankCancelFront.edge_of_ne h

theorem bit_mono {d : Diagram} {a z : Enhancement d} (h : coefficient a z ≠ 0) (j : Crossing d) :
    a.1 j = true → z.1 j = true := by
  obtain ⟨k, he, _⟩ := edge_of_coeff h
  by_cases hj : j = k
  · exact fun _ => hj ▸ he.2.1
  · rw [he.2.2 j hj]
    exact id

/-- The full link-diagram laws proved for the inverse-pair calculation also
apply to either positive triple. -/
theorem differentialLaws {d : Diagram} (hd : d.Valid) (hw : d.word ≠ []) : DifferentialLaws d := by
  have laws := Piccirillo__leeRankCancelFront.diagram_laws hd hw
  exact ⟨Piccirillo__leeRankCancelFront.flow_square laws false, laws.degree⟩

end
end Submission.Obl.Piccirillo__leeRankPositiveTripleFront
