import Submission.P2M.Sol_1317a8f4cd044be88c9c2648c2e95596
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Topology.Covering.Quotient

open Geometry.Equichordal Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_bounded_connection_quotient (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ J : CP2 ≃ₜ CP2,
      Function.Involutive J ∧
      (∀ p : ℂ × ℂ, J (affineToCP2 p) = affineToCP2 (-p)) ∧
      (∀ (b : ℂ) (p q : CP2), CartesianProjectiveRelation b p q ↔
        CartesianProjectiveRelation b (J q) (J p)) ∧
      let W := DirectLimit (BoundaryAnchoredHistory D) T.transition
      let H := {xy : W × W // T.phase xy.1 = J (T.phase xy.2)}
      Nonempty H ∧ T2Space H ∧ SecondCountableTopology H ∧ LocallyCompactSpace H ∧
      ∃ act : AddAction ℤ H,
        letI : AddAction ℤ H := act
        ContinuousConstVAdd ℤ H ∧
        (∀ x : H,
          ((1 : ℤ) +ᵥ x : H).val.1 = T.shift x.val.1 ∧
          T.shift ((1 : ℤ) +ᵥ x : H).val.2 = x.val.2) ∧
        (∀ x : H,
          T.shift ((-1 : ℤ) +ᵥ x : H).val.1 = x.val.1 ∧
          ((-1 : ℤ) +ᵥ x : H).val.2 = T.shift x.val.2) ∧
        (∀ (n : ℤ) (x : H),
          T.parameter (n +ᵥ x : H).val.1 = (D.B.μ : ℂ)^n * T.parameter x.val.1 ∧
          T.parameter (n +ᵥ x : H).val.2 = (D.B.μ : ℂ)^(-n) * T.parameter x.val.2) ∧
        ∃ δ : ℝ, 0 < δ ∧ δ < D.r ∧
          (∀ x : H, δ ≤ max ‖T.parameter x.val.1‖ ‖T.parameter x.val.2‖) ∧
          (∀ x : H,
            T.parameter x.val.1 ≠ 0 ∧ T.parameter x.val.2 ≠ 0 ∧
            D.B.μ * δ^2 ≤ ‖T.parameter x.val.1 * T.parameter x.val.2‖ ∧
            ‖(T.parameter x.val.1 * T.parameter x.val.2)⁻¹‖ ≤ (D.B.μ * δ^2)⁻¹) ∧
          let Q := AddAction.orbitRel.Quotient ℤ H
          let π : H → Q := Quotient.mk (AddAction.orbitRel ℤ H)
          IsAddQuotientCoveringMap π ℤ ∧ T2Space Q ∧ SecondCountableTopology Q ∧
          ∃! g : Q → ℂ,
            Continuous g ∧
            (∀ x : H, g (π x) = (T.parameter x.val.1 * T.parameter x.val.2)⁻¹) ∧
            ∀ q : Q, g q ≠ 0 ∧ ‖g q‖ ≤ (D.B.μ * δ^2)⁻¹ := by
  first
    | (revert cfg D T; exact @_root_.P2M_Sol_1317a8f4cd044be88c9c2648c2e95596.solution)
    | (revert cfg D T; exact no_implicit_lambda% _root_.P2M_Sol_1317a8f4cd044be88c9c2648c2e95596.solution)
    | (revert cfg D T; exact _root_.P2M_Sol_1317a8f4cd044be88c9c2648c2e95596.solution)
    | (apply _root_.P2M_Sol_1317a8f4cd044be88c9c2648c2e95596.solution <;> assumption)
    | exact _root_.P2M_Sol_1317a8f4cd044be88c9c2648c2e95596.solution
    | (intros; apply _root_.P2M_Sol_1317a8f4cd044be88c9c2648c2e95596.solution <;> assumption)
