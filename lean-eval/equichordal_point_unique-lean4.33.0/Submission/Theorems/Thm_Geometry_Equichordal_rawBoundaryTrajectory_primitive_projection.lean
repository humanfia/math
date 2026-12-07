import Submission.P2M.Sol_f461435ccaf24a66b0f73f1887771681
import Submission.Definitions.Def_Geometry_Equichordal_PrimitiveBoundaryHistoryModels
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories

open Geometry.Equichordal Set Filter Topology Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_primitive_projection (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (M : ∀ n : ℕ, PrimitiveBoundaryHistoryModel cfg D n)
    (f : ∀ i j, i ≤ j → C((M i).carrier, (M j).carrier))
    [DirectedSystem (fun n => (M n).carrier) (f · · ·)]
    (hstage : ∀ n, IsOpenEmbedding (fun x : (M n).carrier =>
      (⟦⟨n, x⟩⟧ : DirectLimit (fun n => (M n).carrier) f)))
    (P : DirectLimit (fun n => (M n).carrier) f →
      DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hP : ∀ n (x : (M n).carrier), P ⟦⟨n, x⟩⟧ = ⟦⟨n, (M n).history x⟩⟧) :
    Injective (pointedImageGerm P) ∧
      (∀ x, ∃ U : Set (DirectLimit (fun n => (M n).carrier) f),
        IsOpen U ∧ x ∈ U ∧ InjOn P U) ∧
      (∀ x, ¬ ∀ᶠ y in 𝓝 x, P y = P x) ∧
      ∀ n (x : (M n).carrier), Filter.map P (𝓝 ⟦⟨n, x⟩⟧) =
        Filter.map (fun H : BoundaryAnchoredHistory D n =>
          (⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition))
          (Filter.map (M n).history (𝓝 x)) := by
  first
    | (revert cfg D T M f hstage P hP; exact @_root_.P2M_Sol_f461435ccaf24a66b0f73f1887771681.solution)
    | (revert cfg D T M f hstage P hP; exact no_implicit_lambda% _root_.P2M_Sol_f461435ccaf24a66b0f73f1887771681.solution)
    | (revert cfg D T M f hstage P hP; exact _root_.P2M_Sol_f461435ccaf24a66b0f73f1887771681.solution)
    | (apply _root_.P2M_Sol_f461435ccaf24a66b0f73f1887771681.solution <;> assumption)
    | exact _root_.P2M_Sol_f461435ccaf24a66b0f73f1887771681.solution
    | (intros; apply _root_.P2M_Sol_f461435ccaf24a66b0f73f1887771681.solution <;> assumption)
