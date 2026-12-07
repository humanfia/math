import Submission.P2M.Sol_bb08a2410f25412385963ac511bebc2f
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Mathlib.Topology.DiscreteSubset
import Mathlib.Geometry.Manifold.ChartedSpace

open Geometry.Equichordal Set Filter Topology Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_matching_regular_completion (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {M X : Type*} [TopologicalSpace M] [T1Space M]
    [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (P : M → DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hP : Continuous P) (hPf : ∀ y, (P ⁻¹' {y}).Finite)
    (hrange : range P ⊆ closure T.regularAffineLocus)
    (π : X → M × M) (hπ : Continuous π)
    (hfst : ∀ y, IsDiscrete ((fun x => (π x).1) ⁻¹' {y}))
    (hsnd : ∀ y, IsDiscrete ((fun x => (π x).2) ⁻¹' {y}))
    (hR : IsProperMap (fun x => (P (π x).1, P (π x).2))) :
    let G : Set X := {x | P (π x).1 ∈ T.regularAffineLocus ∧
      P (π x).2 ∈ T.regularAffineLocus}
    IsOpen G ∧ Dense G ∧ IsDiscrete Gᶜ ∧
      (∀ K : Set X, IsCompact K → (K \ G).Finite) ∧
      range (fun x => (P (π x).1, P (π x).2)) =
        closure ((fun x => (P (π x).1, P (π x).2)) '' G) := by
  first
    | (revert cfg D T M X P hP hPf hrange π hπ hfst hsnd hR; exact @_root_.P2M_Sol_bb08a2410f25412385963ac511bebc2f.solution)
    | (revert cfg D T M X P hP hPf hrange π hπ hfst hsnd hR; exact no_implicit_lambda% _root_.P2M_Sol_bb08a2410f25412385963ac511bebc2f.solution)
    | (revert cfg D T M X P hP hPf hrange π hπ hfst hsnd hR; exact _root_.P2M_Sol_bb08a2410f25412385963ac511bebc2f.solution)
    | (apply _root_.P2M_Sol_bb08a2410f25412385963ac511bebc2f.solution <;> assumption)
    | exact _root_.P2M_Sol_bb08a2410f25412385963ac511bebc2f.solution
    | (intros; apply _root_.P2M_Sol_bb08a2410f25412385963ac511bebc2f.solution <;> assumption)
