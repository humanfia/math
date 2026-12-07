import Submission.P2M.Sol_388c2acd8fe9447486a5fbb094d76814
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories

open Geometry.Equichordal LeanEval.Geometry.Equichordal Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_two_sided_shift (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ J : CP2 ≃ₜ CP2,
      Function.Involutive J ∧
      (∀ p : ℂ × ℂ, J (affineToCP2 p) = affineToCP2 (-p)) ∧
      (∀ (b : ℂ) (p q : CP2), CartesianProjectiveRelation b p q ↔
        CartesianProjectiveRelation b (J q) (J p)) ∧
      let W := DirectLimit (BoundaryAnchoredHistory D) T.transition
      let H := {xy : W × W // T.phase xy.1 = J (T.phase xy.2)}
      Nonempty H ∧ T2Space H ∧ SecondCountableTopology H ∧ LocallyCompactSpace H ∧
      ∃ S : H ≃ₜ H,
        (∀ x, (S x).val.1 = T.shift x.val.1 ∧ T.shift (S x).val.2 = x.val.2) ∧
        (∀ x, T.shift (S.symm x).val.1 = x.val.1 ∧ (S.symm x).val.2 = T.shift x.val.2) ∧
        (∀ (n : ℤ) (x : H),
          T.parameter ((S ^ n) x).val.1 = (D.B.μ : ℂ) ^ n * T.parameter x.val.1 ∧
          T.parameter ((S ^ n) x).val.2 = (D.B.μ : ℂ) ^ (-n) * T.parameter x.val.2) ∧
        (∀ (n : ℤ) (x : H),
          T.parameter ((S ^ n) x).val.1 * T.parameter ((S ^ n) x).val.2 =
            T.parameter x.val.1 * T.parameter x.val.2) ∧
        (∀ x, CartesianProjectiveRelation (cfg.b : ℂ)
          (T.phase x.val.1) (T.phase (S x).val.1)) ∧
        ∀ F : H → H,
          (∀ x, (F x).val.1 = T.shift x.val.1 ∧ T.shift (F x).val.2 = x.val.2) → F = S := by
  first
    | (revert cfg D T; exact @_root_.P2M_Sol_388c2acd8fe9447486a5fbb094d76814.solution)
    | (revert cfg D T; exact no_implicit_lambda% _root_.P2M_Sol_388c2acd8fe9447486a5fbb094d76814.solution)
    | (revert cfg D T; exact _root_.P2M_Sol_388c2acd8fe9447486a5fbb094d76814.solution)
    | (apply _root_.P2M_Sol_388c2acd8fe9447486a5fbb094d76814.solution <;> assumption)
    | exact _root_.P2M_Sol_388c2acd8fe9447486a5fbb094d76814.solution
    | (intros; apply _root_.P2M_Sol_388c2acd8fe9447486a5fbb094d76814.solution <;> assumption)
