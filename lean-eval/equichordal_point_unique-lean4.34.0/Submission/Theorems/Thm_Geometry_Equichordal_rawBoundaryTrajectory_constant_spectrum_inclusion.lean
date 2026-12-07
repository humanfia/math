import Submission.P2M.Sol_70ba326422a64b76b20d91de6bccbf8d
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_HorizontalConstantProductSpectrum
import Mathlib.Topology.DerivedSet

open Geometry.Equichordal Set Filter Topology Metric Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_constant_spectrum_inclusion (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (J : CP2 → CP2) (hJa : ∀ v : ℂ × ℂ, J (affineToCP2 v) = affineToCP2 (-v)) :
    boundaryHorizontalConstantProductSpectrum D ⊆
      (fun y : DirectLimit (BoundaryAnchoredHistory D) T.transition ×
        DirectLimit (BoundaryAnchoredHistory D) T.transition =>
          T.parameter y.1 * T.parameter y.2) ''
      derivedSet {y | y.1 ∈ closure T.regularAffineLocus ∧
        y.2 ∈ closure T.regularAffineLocus ∧ T.phase y.1 = J (T.phase y.2)} := by
  first
    | (revert cfg D T J hJa; exact @_root_.P2M_Sol_70ba326422a64b76b20d91de6bccbf8d.solution)
    | (revert cfg D T J hJa; exact no_implicit_lambda% _root_.P2M_Sol_70ba326422a64b76b20d91de6bccbf8d.solution)
    | (revert cfg D T J hJa; exact _root_.P2M_Sol_70ba326422a64b76b20d91de6bccbf8d.solution)
    | (apply _root_.P2M_Sol_70ba326422a64b76b20d91de6bccbf8d.solution <;> assumption)
    | exact _root_.P2M_Sol_70ba326422a64b76b20d91de6bccbf8d.solution
    | (intros; apply _root_.P2M_Sol_70ba326422a64b76b20d91de6bccbf8d.solution <;> assumption)
