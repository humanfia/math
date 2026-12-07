import Submission.Lib.PolyhedralPairs
import Submission.Lib.PolyhedralTorus
import Submission.Lib.EdgeCirclePolygon
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.PolygonChart

open LeanEval.KnotTheory Set Submission.Lib

theorem Submission.Piccirillo.productTubeOfEdgeCircle :
    ∀ (b : AffineBasis (Fin 4) ℝ R3) (A : Set R3),
      A ⊆ interior (PolyhedralPairs.solid b) → Nonempty (Circle ≃ₜ A) →
      PolyhedralPairs.HasEdgeTriangulation (PolyhedralPairs.solid b) A →
      ∃ e : PolyhedralTorus.Chart (PolyhedralPairs.solid b),
        e.mark = A ∧ e.HasAffineFormulas := by
  intro b A hin hcircle htri
  obtain ⟨P,hP,rfl⟩ := EdgeCirclePolygon.exists_simple_polygon_of_edgeCircle htri hcircle
  exact Submission.Obl.Piccirillo__productTubeOfEdgeCircle.TubeModel.chart_of_polygon hP hin
