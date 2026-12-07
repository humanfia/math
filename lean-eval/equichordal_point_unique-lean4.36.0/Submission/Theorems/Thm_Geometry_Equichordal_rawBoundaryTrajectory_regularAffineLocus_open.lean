import Submission.P2M.Sol_da64e1bfeb56486f93bf89899b355866
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Order.Filter.AtTopBot.Basic

open Geometry.Equichordal Set Topology Filter
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_regularAffineLocus_open (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    IsOpen T.regularAffineLocus ∧ T.realLocus ⊆ T.regularAffineLocus ∧
      MapsTo T.shift T.regularAffineLocus T.regularAffineLocus ∧
      (∀ K : Set (DirectLimit (BoundaryAnchoredHistory D) T.transition), IsCompact K →
        ∀ᶠ n : ℕ in atTop, MapsTo (T.shift^[n]) K T.regularAffineLocus) ∧
      IsLocalHomeomorphOn T.parameter T.regularAffineLocus ∧
      IsLocalHomeomorphOn T.shift T.regularAffineLocus := by
  first
    | (revert cfg D T; exact @_root_.P2M_Sol_da64e1bfeb56486f93bf89899b355866.solution)
    | (revert cfg D T; exact no_implicit_lambda% _root_.P2M_Sol_da64e1bfeb56486f93bf89899b355866.solution)
    | (revert cfg D T; exact _root_.P2M_Sol_da64e1bfeb56486f93bf89899b355866.solution)
    | (apply _root_.P2M_Sol_da64e1bfeb56486f93bf89899b355866.solution <;> assumption)
    | exact _root_.P2M_Sol_da64e1bfeb56486f93bf89899b355866.solution
    | (intros; apply _root_.P2M_Sol_da64e1bfeb56486f93bf89899b355866.solution <;> assumption)
