import Submission.P2M.Sol_ea653d0f7e6449c9ac90ba7d60d55690
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_HorizontalEndpointMatches
import Mathlib.Topology.DerivedSet

open Geometry.Equichordal Set Filter Topology Metric Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_horizontal_endpoint_derived_lift (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) (N : ℕ)
    (J : CP2 → CP2) (hJa : ∀ v : ℂ × ℂ, J (affineToCP2 v) = affineToCP2 (-v))
    (w : ball (0 : ℂ) D.r × ball (0 : ℂ) D.r)
    (hw : w ∈ derivedSet (boundaryHorizontalEndpointMatches D N)) :
    ∃ y : DirectLimit (BoundaryAnchoredHistory D) T.transition ×
        DirectLimit (BoundaryAnchoredHistory D) T.transition,
      y ∈ derivedSet {y | y.1 ∈ closure T.regularAffineLocus ∧
        y.2 ∈ closure T.regularAffineLocus ∧ T.phase y.1 = J (T.phase y.2)} ∧
      T.parameter y.1 = w.1.val ∧
      T.parameter y.2 = ((D.B.μ : ℂ)^N)⁻¹ * w.2.val := by
  first
    | (revert cfg D T N J hJa w hw; exact @_root_.P2M_Sol_ea653d0f7e6449c9ac90ba7d60d55690.solution)
    | (revert cfg D T N J hJa w hw; exact no_implicit_lambda% _root_.P2M_Sol_ea653d0f7e6449c9ac90ba7d60d55690.solution)
    | (revert cfg D T N J hJa w hw; exact _root_.P2M_Sol_ea653d0f7e6449c9ac90ba7d60d55690.solution)
    | (apply _root_.P2M_Sol_ea653d0f7e6449c9ac90ba7d60d55690.solution <;> assumption)
    | exact _root_.P2M_Sol_ea653d0f7e6449c9ac90ba7d60d55690.solution
    | (intros; apply _root_.P2M_Sol_ea653d0f7e6449c9ac90ba7d60d55690.solution <;> assumption)
