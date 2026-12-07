import Submission.P2M.Sol_724b3003c8a04e7a80b53f070d53e361
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens

open Geometry.Equichordal Set Filter Topology Metric Function TopologicalSpace
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_constant_product_component_finite_cover (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (P : X → (Fin 2 → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P)
    (hs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => T.parameter (P x 0)))
    (hn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, T.parameter (P y 0) = T.parameter (P x 0))
    (hprod : IsLocallyConstant (fun x => T.parameter (P x 0) * T.parameter (P x 1)))
    (U : Opens ℂ) (hU : IsConnected (U : Set ℂ))
    (a B : ℝ) (ha : 0 < a) (hUa : ∀ z ∈ U, a ≤ ‖z‖)
    (hUB : ∀ z ∈ U, ‖z‖ ≤ B)
    (x : X) (hx : T.parameter (P x 0) ∈ U) :
    ∃ V : Opens X,
      (V : Set X) = connectedComponentIn ((fun x => T.parameter (P x 0)) ⁻¹' U) x ∧
      IsConnected (V : Set X) ∧ IsCompact (closure (V : Set X)) ∧
      (∀ y : V, T.parameter (P y.val 0) * T.parameter (P y.val 1) =
        T.parameter (P x 0) * T.parameter (P x 1)) ∧
      ∃ q : V → U, (∀ y, (q y).val = T.parameter (P y.val 0)) ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q ∧ IsProperMap q ∧ IsOpenMap q ∧
        Surjective q ∧ ∀ z : U, (q ⁻¹' {z}).Finite := by
  first
    | (revert cfg D T X P hP hs hn hprod U hU a B ha hUa hUB x hx; exact @_root_.P2M_Sol_724b3003c8a04e7a80b53f070d53e361.solution)
    | (revert cfg D T X P hP hs hn hprod U hU a B ha hUa hUB x hx; exact no_implicit_lambda% _root_.P2M_Sol_724b3003c8a04e7a80b53f070d53e361.solution)
    | (revert cfg D T X P hP hs hn hprod U hU a B ha hUa hUB x hx; exact _root_.P2M_Sol_724b3003c8a04e7a80b53f070d53e361.solution)
    | (apply _root_.P2M_Sol_724b3003c8a04e7a80b53f070d53e361.solution <;> assumption)
    | exact _root_.P2M_Sol_724b3003c8a04e7a80b53f070d53e361.solution
    | (intros; apply _root_.P2M_Sol_724b3003c8a04e7a80b53f070d53e361.solution <;> assumption)
