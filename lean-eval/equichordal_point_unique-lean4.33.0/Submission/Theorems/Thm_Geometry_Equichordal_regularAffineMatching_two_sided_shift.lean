import Submission.P2M.Sol_14882ba966c54c45a3dbe56cd7c99e57
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineMatching

open Geometry.Equichordal Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.regularAffineMatching_two_sided_shift (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ S : T.RegularAffineMatching ≃ₜ T.RegularAffineMatching,
      (∀ x, (S x).val.1.val = T.shift x.val.1.val ∧
        T.shift (S x).val.2.val = x.val.2.val) ∧
      (∀ x, T.shift (S.symm x).val.1.val = x.val.1.val ∧
        (S.symm x).val.2.val = T.shift x.val.2.val) ∧
      (∀ x,
        T.parameter (S x).val.1.val = (D.B.μ : ℂ) * T.parameter x.val.1.val ∧
        T.parameter (S x).val.2.val = (D.B.μ : ℂ)⁻¹ * T.parameter x.val.2.val) ∧
      (∀ x,
        T.parameter (S.symm x).val.1.val = (D.B.μ : ℂ)⁻¹ * T.parameter x.val.1.val ∧
        T.parameter (S.symm x).val.2.val = (D.B.μ : ℂ) * T.parameter x.val.2.val) ∧
      (∀ x, CartesianAffineRelation (cfg.b : ℂ)
        (T.regularAffinePhase x.val.1) (T.regularAffinePhase (S x).val.1)) ∧
      ∀ F : T.RegularAffineMatching → T.RegularAffineMatching,
        (∀ x, (F x).val.1.val = T.shift x.val.1.val ∧
          T.shift (F x).val.2.val = x.val.2.val) → F = S := by
  first
    | (revert cfg D T; exact @_root_.P2M_Sol_14882ba966c54c45a3dbe56cd7c99e57.solution)
    | (revert cfg D T; exact no_implicit_lambda% _root_.P2M_Sol_14882ba966c54c45a3dbe56cd7c99e57.solution)
    | (revert cfg D T; exact _root_.P2M_Sol_14882ba966c54c45a3dbe56cd7c99e57.solution)
    | (apply _root_.P2M_Sol_14882ba966c54c45a3dbe56cd7c99e57.solution <;> assumption)
    | exact _root_.P2M_Sol_14882ba966c54c45a3dbe56cd7c99e57.solution
    | (intros; apply _root_.P2M_Sol_14882ba966c54c45a3dbe56cd7c99e57.solution <;> assumption)
