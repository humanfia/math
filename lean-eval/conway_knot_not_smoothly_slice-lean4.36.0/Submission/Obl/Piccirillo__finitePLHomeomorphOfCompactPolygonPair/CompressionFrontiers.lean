import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.TerminalBoundary
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.BoundarySpheres

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set

/-- The component recognition theorem for a finite lifted frontier supplies
the spherical boundary condition of the terminal compression. -/
theorem terminal_spherical_frontiers : Compression.SphericalFrontiers := by
  intro Y _ _ q V hq compact path charts sections ι _ sheets cover _ _ x
  letI : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp path
  exact sphere_of_terminal_frontier hq compact charts sections sheets cover x

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
