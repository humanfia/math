-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/RelativeAlignment/PlanarAnnulus.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanClosed

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.RelativeAlignment
open Set Metric
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_disjoint_alignment.RoundAnnulus, obligation o211, Submission/Obl/hs_grid_relative_disjoint_alignment/PlanarAnnulus.lean:14-14, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_grid_relative_disjoint_alignment | open Set Metric Schoenflies | open Submission.Obl.hs_surface_circle_finite_position | open Submission.Obl.hs_sphere_graph_isotopy
abbrev RoundAnnulus : Set Plane := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.RelativeAlignment

