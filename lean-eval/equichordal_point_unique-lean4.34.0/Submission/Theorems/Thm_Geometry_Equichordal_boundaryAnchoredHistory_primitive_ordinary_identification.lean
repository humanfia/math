import Submission.P2M.Sol_93e7e55466fe452aa47eeca732a734e4
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Data.Set.Card

open Geometry.Equichordal Set Filter Topology Metric Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnchoredHistory_primitive_ordinary_identification (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    {X : Type*} [TopologicalSpace X]
    (p : X → BoundaryAnchoredHistory D n) (hp : Continuous p)
    (hopen : IsOpenMap (fun x => anchoredHistoryParameter (p x)))
    (hsep : Injective (pointedImageGerm p))
    (hcover : ∀ H : BoundaryAnchoredHistory D n, H.IsOrdinary → ∃ x, p x = H) :
    IsLocalHomeomorphOn p {x | (p x).IsOrdinary} ∧
    IsLocalHomeomorphOn (fun x => anchoredHistoryParameter (p x))
      {x | (p x).IsOrdinary} ∧
    IsLocalHomeomorphOn (fun x => anchoredHistoryParameter (p x))
      {x | (anchoredHistoryParameter (p x)).val = 0} ∧
    InjOn p {x | (p x).IsOrdinary} ∧
    (∃ e : {x : X | (p x).IsOrdinary} ≃ₜ
        {H : BoundaryAnchoredHistory D n | H.IsOrdinary},
      ∀ x, (e x).val = p x.val) ∧
    (∀ H : BoundaryAnchoredHistory D n, H.IsOrdinary → ∃! x, p x = H) ∧
    {x : X | (anchoredHistoryParameter (p x)).val = 0}.Finite ∧
    {x : X | (anchoredHistoryParameter (p x)).val = 0}.ncard = 2 ^ n := by
  first
    | (revert cfg D n X p hp hopen hsep hcover; exact @_root_.P2M_Sol_93e7e55466fe452aa47eeca732a734e4.solution)
    | (revert cfg D n X p hp hopen hsep hcover; exact no_implicit_lambda% _root_.P2M_Sol_93e7e55466fe452aa47eeca732a734e4.solution)
    | (revert cfg D n X p hp hopen hsep hcover; exact _root_.P2M_Sol_93e7e55466fe452aa47eeca732a734e4.solution)
    | (apply _root_.P2M_Sol_93e7e55466fe452aa47eeca732a734e4.solution <;> assumption)
    | exact _root_.P2M_Sol_93e7e55466fe452aa47eeca732a734e4.solution
    | (intros; apply _root_.P2M_Sol_93e7e55466fe452aa47eeca732a734e4.solution <;> assumption)
