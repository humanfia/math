import Submission.P2M.Sol_0fd7dbbcce504df18e1e463de2394076
import Submission.Definitions.Def_Geometry_Equichordal_PrimitiveBoundaryHistoryModels
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Homeomorph.Lemmas

open Geometry.Equichordal Set Filter Topology Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_primitive_model_ordinary_identification (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (N : ∀ n : ℕ, PrimitiveBoundaryHistoryModel cfg D n)
    {X : Type*} [TopologicalSpace X]
    (P : X → DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hP : IsProperMap P)
    (hfib : ∀ n (H : BoundaryAnchoredHistory D n),
      (P ⁻¹' {(⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)}).ncard =
        ((N n).history ⁻¹' {H}).ncard) :
    (∀ y ∈ T.regularAffineLocus, ∃! x, P x = y) ∧
      (∃ e : (P ⁻¹' T.regularAffineLocus) ≃ₜ T.regularAffineLocus,
        ∀ x, (e x).val = P x.val) ∧
      IsLocalHomeomorphOn P (P ⁻¹' T.regularAffineLocus) ∧
      IsLocalHomeomorphOn (T.parameter ∘ P) (P ⁻¹' T.regularAffineLocus) := by
  first
    | (revert cfg D T N X P hP hfib; exact @_root_.P2M_Sol_0fd7dbbcce504df18e1e463de2394076.solution)
    | (revert cfg D T N X P hP hfib; exact no_implicit_lambda% _root_.P2M_Sol_0fd7dbbcce504df18e1e463de2394076.solution)
    | (revert cfg D T N X P hP hfib; exact _root_.P2M_Sol_0fd7dbbcce504df18e1e463de2394076.solution)
    | (apply _root_.P2M_Sol_0fd7dbbcce504df18e1e463de2394076.solution <;> assumption)
    | exact _root_.P2M_Sol_0fd7dbbcce504df18e1e463de2394076.solution
    | (intros; apply _root_.P2M_Sol_0fd7dbbcce504df18e1e463de2394076.solution <;> assumption)
