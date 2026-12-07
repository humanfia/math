-- Adapted from this LOT tree, o053/x0123 at 01c702b, Submission/Obl/Piccirillo__finitePLOfOrientedLinkPair/MatchedTubes.lean.
import Submission.Lib.LocalTorusComparison
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.PolygonChart
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Reduction
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.SelectionMesh
import Submission.Lib.TorusChartGluing

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening

open LeanEval.KnotTheory Set Submission.Lib.TorusChartGluing
open Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus
open Submission.Lib.OrientedPolygonMoves Submission.Lib.PolygonalMoves

/-- Adjust a topological equivalence on a prescribed neighborhood so that it
identifies two PL tubes around the original component images. -/
abbrev LocalTubeMatching := Submission.Lib.LocalTorusComparison.LocalTubeMatching

/-- The boundary-preserving filling step on the single fixed model (o064). -/
def ModelFilling : Prop :=
  ∀ u : tube ≃ₜ tube, ∃ v : tube ≃ₜ tube,
    (∀ x : tube, x.val ∈ frontier tube → v x = u x) ∧ Carries v core core ∧
    ∃ W : Set R3, IsOpen W ∧ core ⊆ W ∧ W ⊆ tube ∧ HasAffineFormulas v W

/-- The constructed polygon product charts, a local comparison of tube carriers,
a model filling and a germ extension give an oriented finite PL link map. -/
theorem finitePL_of_matched_tubes (matchTubes : LocalTubeMatching)
    (fill : ModelFilling) (approx : OpenApproximation) (L M : Set PLKnot) (h : R3 ≃ₜ R3)
    (K : Set R3) (hL : IsLink L) (hM : IsLink M) (hK : IsCompact K) (hfix : EqOn h id Kᶜ)
    (hc : CarriesLink h L M) : ∃ g : R3 ≃ₜ R3, FinitePL g ∧ CarriesLink g L M := by
  apply finitePL_of_supported_core _ approx L M h K hL hM hK hfix hc
  intro b P Q U H hp hq openU hPU hUD hQD hbd hPQ
  obtain ⟨e, he, ePL⟩ := Submission.Obl.Piccirillo__productTubeOfEdgeCircle.TubeModel.chart_of_polygon
    hp (hPU.trans hUD)
  obtain ⟨f, hf, fPL⟩ := Submission.Obl.Piccirillo__productTubeOfEdgeCircle.TubeModel.chart_of_polygon hq hQD
  obtain ⟨p, q, t, hpl, hql, hpe, hqf, hpU, toff, ht⟩ :=
    matchTubes b e f H U ePL fPL hbd (by simpa [he, hf] using hPQ) openU (he ▸ hPU) hUD
  obtain ⟨k, koff, hk, W, hW, hPW, hWp, kPL⟩ := paste_model_filling p q hpl hql t ht fill
  rw [hpe, he] at hPW
  obtain ⟨T, hfin, hPT, hTW, ha⟩ := mesh_of_formulas k (isCompact_polygon P)
    hW hPW (hWp.trans (hpU.trans (hUD.trans interior_subset))) kPL
  refine ⟨k, T, fun x hx => (koff x (fun h => hx (hpU h))).trans (toff x hx), ?_,
    hfin, hPT, hTW.trans (hWp.trans hpU), ha⟩
  simpa only [hpe, hqf, he, hf] using hk

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening
