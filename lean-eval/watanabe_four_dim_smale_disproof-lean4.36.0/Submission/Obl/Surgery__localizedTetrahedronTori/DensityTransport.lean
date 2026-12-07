import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CapCancellation

/-! The scalar Jacobian formula for two tetrahedron densities. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.DensityTransport
open Submission.Lib Submission.Lib.TetrahedronIntegral
open private six_edge_change coeff from Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CapCancellation

noncomputable section

private abbrev EdgeFamily := Fin 6 → Total [⋀^Fin 3]→L[ℝ] ℝ

private def rows (η : ThreeForm PolarChart) (z : Total) : EdgeFamily :=
  fun i ↦ pull (edgeProjection i) (interior η) z

private def evaluate (a : EdgeFamily) : ℝ := coeff (DiskGraphForms.edgeWedge a)

private theorem evaluate_change (a b : EdgeFamily) (L : Total →L[ℝ] Total)
    (h : ∀ i, a i = (b i).compContinuousLinearMap L) :
    evaluate a = L.det * evaluate b := six_edge_change a b L h

private theorem density_rows (η : ThreeForm PolarChart) (z : Total) :
    density η z = evaluate (rows η z) := by
  unfold density evaluate rows coeff
  rfl

theorem density_change {η ξ : ThreeForm PolarChart} {z w : Total} (L : Total →L[ℝ] Total)
    (h : ∀ i, pull (edgeProjection i) (interior η) z =
      (pull (edgeProjection i) (interior ξ) w).compContinuousLinearMap L) :
    density η z = L.det * density ξ w :=
  (density_rows η z).trans ((evaluate_change (rows η z) (rows ξ w) L h).trans
    (congrArg (fun v : ℝ ↦ L.det * v) (density_rows ξ w).symm))

end
end Submission.Obl.Surgery__localizedTetrahedronTori.DensityTransport
