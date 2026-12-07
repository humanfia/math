import Submission.P2M.Sol_f5df8ac204b6431db6f05ab6d694b9dd
import Submission.Definitions.Def_Geometry_Equichordal_PrimitiveBoundaryHistoryModels
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Geometry.Equichordal Set Metric Filter Topology Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.primitiveBoundaryHistoryModel_proper_drop (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    (M : PrimitiveBoundaryHistoryModel cfg D n)
    (N : PrimitiveBoundaryHistoryModel cfg D (n + 1)) :
    ∃ δ : N.carrier → M.carrier,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω δ ∧ IsOpenMap δ ∧ IsProperMap δ ∧
      (∀ x, (δ ⁻¹' {x}).Finite) ∧ Surjective δ ∧
      (∀ y, M.history (δ y) = anchoredHistoryDrop n (N.history y)) ∧
      (∀ y, anchoredHistoryParameter (M.history (δ y)) =
        anchoredHistoryParameter (N.history y)) ∧
      (∀ y (j : Fin (n + 1)), anchoredHistoryPhase (M.history (δ y)) j =
        anchoredHistoryPhase (N.history y) j.succ) ∧
      (∀ y, pointedImageGerm M.history (δ y) =
        pointedImageGerm (fun z =>
          (anchoredHistoryDrop n (N.history z) : BoundaryAnchoredHistory D n)) y) ∧
      ∀ k : N.carrier → M.carrier, Continuous k →
        (∀ y, M.history (k y) = anchoredHistoryDrop n (N.history y)) → k = δ := by
  first
    | (revert cfg D n M N; exact @_root_.P2M_Sol_f5df8ac204b6431db6f05ab6d694b9dd.solution)
    | (revert cfg D n M N; exact no_implicit_lambda% _root_.P2M_Sol_f5df8ac204b6431db6f05ab6d694b9dd.solution)
    | (revert cfg D n M N; exact _root_.P2M_Sol_f5df8ac204b6431db6f05ab6d694b9dd.solution)
    | (apply _root_.P2M_Sol_f5df8ac204b6431db6f05ab6d694b9dd.solution <;> assumption)
    | exact _root_.P2M_Sol_f5df8ac204b6431db6f05ab6d694b9dd.solution
    | (intros; apply _root_.P2M_Sol_f5df8ac204b6431db6f05ab6d694b9dd.solution <;> assumption)
