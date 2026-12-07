import Submission.Lib.OrientedPolygonMoves
import Submission.Lib.RibbonPresentation
import Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid.PolygonFamily

theorem Submission.Piccirillo.orientedPolygonsOfValidBraid :
    ∀ d : Submission.Lib.RibbonPresentation.Diagram, d.Valid →
      ∃ L : Set LeanEval.KnotTheory.PLKnot,
        Submission.Lib.OrientedPolygonMoves.IsLink L ∧
        Submission.Lib.OrientedPolygonMoves.Represents d L :=
  Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid.polygonFamily
