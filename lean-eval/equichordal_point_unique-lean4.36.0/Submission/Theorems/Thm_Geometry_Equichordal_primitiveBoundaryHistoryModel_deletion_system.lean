import Submission.P2M.Sol_420e5ea2c3d24b53b8103fed43842ae6
import Submission.Definitions.Def_Geometry_Equichordal_PrimitiveBoundaryHistoryModels
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Geometry.Equichordal Set Metric Filter Topology Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.primitiveBoundaryHistoryModel_deletion_system (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (h : ∀ z, CartesianProjectiveRelation (cfg.b : ℂ)
      (boundaryHistoryAnchor D z) (boundaryHistoryAnchor D (boundaryHistoryScale D z)))
    (P : ∀ n, PrimitiveBoundaryHistoryModel cfg D n)
    (e : ∀ n, (P n).carrier → (P (n + 1)).carrier)
    (hea : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (e n))
    (heo : ∀ n, IsOpenMap (e n))
    (heformula : ∀ n x, (P (n + 1)).history (e n x) =
      anchoredHistoryAppend (boundaryHistoryScale D) h n ((P n).history x)) :
    ∃ δ : ∀ n, (P (n + 1)).carrier → (P n).carrier,
      (∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (δ n)) ∧
      (∀ n, IsOpenMap (δ n)) ∧ (∀ n, IsProperMap (δ n)) ∧
      (∀ n x, (δ n ⁻¹' {x}).Finite) ∧ (∀ n, Surjective (δ n)) ∧
      (∀ n x, (P n).history (δ n x) = anchoredHistoryDrop n ((P (n + 1)).history x)) ∧
      (∀ n x, δ (n + 1) (e (n + 1) x) = e n (δ n x)) ∧
      (∀ n x, anchoredHistoryParameter ((P n).history (δ n x)) =
        anchoredHistoryParameter ((P (n + 1)).history x)) ∧
      (∀ n x (j : Fin (n + 1)), anchoredHistoryPhase ((P n).history (δ n x)) j =
        anchoredHistoryPhase ((P (n + 1)).history x) j.succ) ∧
      ∀ d : ∀ n, (P (n + 1)).carrier → (P n).carrier,
        (∀ n, Continuous (d n)) →
        (∀ n x, (P n).history (d n x) = anchoredHistoryDrop n ((P (n + 1)).history x)) → d = δ := by
  first
    | (revert cfg D h P e hea heo heformula; exact @_root_.P2M_Sol_420e5ea2c3d24b53b8103fed43842ae6.solution)
    | (revert cfg D h P e hea heo heformula; exact no_implicit_lambda% _root_.P2M_Sol_420e5ea2c3d24b53b8103fed43842ae6.solution)
    | (revert cfg D h P e hea heo heformula; exact _root_.P2M_Sol_420e5ea2c3d24b53b8103fed43842ae6.solution)
    | (apply _root_.P2M_Sol_420e5ea2c3d24b53b8103fed43842ae6.solution <;> assumption)
    | exact _root_.P2M_Sol_420e5ea2c3d24b53b8103fed43842ae6.solution
    | (intros; apply _root_.P2M_Sol_420e5ea2c3d24b53b8103fed43842ae6.solution <;> assumption)
