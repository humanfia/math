import Submission.P2M.Sol_e5bc92fa598f40b0af844534468c974b
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveHistoryTopology
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open Geometry.Equichordal Filter Set Topology Metric
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnchoredHistory_homogeneous_discriminant_germs {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M]
    (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    (q : M → ball (0 : ℂ) D.r) (hclosed : IsClosedMap q) (hopen : IsOpenMap q)
    (H : M → BoundaryAnchoredHistory D n) (hH : Continuous H)
    (hparam : ∀ x, anchoredHistoryParameter (H x) = q x)
    (V : Fin (n + 1) → M → Fin 3 → ℂ)
    (hV : ∀ i, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω (V i))
    (hheight : ∀ i x, ¬ ∀ᶠ y in 𝓝 x, V i y 2 = 0)
    (hphase : ∀ i x (h : V i x ≠ 0),
      anchoredHistoryPhase (H x) i = projectivizeVector 2 (V i x) h) :
    (∀ i x, ¬ ∀ᶠ y in 𝓝 x,
      (V i y 0 - (cfg.b : ℂ) * V i y 2) ^ 2 + V i y 1 ^ 2 = 0) ∧
    (∀ i x, ¬ ∀ᶠ y in 𝓝 x,
      (V i y 0 + (cfg.b : ℂ) * V i y 2) ^ 2 + V i y 1 ^ 2 = 0) := by
  first
    | (revert M cfg D n q hclosed hopen H hH hparam V hV hheight hphase; exact @_root_.P2M_Sol_e5bc92fa598f40b0af844534468c974b.solution)
    | (revert M cfg D n q hclosed hopen H hH hparam V hV hheight hphase; exact no_implicit_lambda% _root_.P2M_Sol_e5bc92fa598f40b0af844534468c974b.solution)
    | (revert M cfg D n q hclosed hopen H hH hparam V hV hheight hphase; exact _root_.P2M_Sol_e5bc92fa598f40b0af844534468c974b.solution)
    | (apply _root_.P2M_Sol_e5bc92fa598f40b0af844534468c974b.solution <;> assumption)
    | exact _root_.P2M_Sol_e5bc92fa598f40b0af844534468c974b.solution
    | (intros; apply _root_.P2M_Sol_e5bc92fa598f40b0af844534468c974b.solution <;> assumption)
