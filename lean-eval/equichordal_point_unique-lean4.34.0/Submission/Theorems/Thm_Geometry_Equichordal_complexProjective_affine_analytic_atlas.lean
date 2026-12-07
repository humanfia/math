import Submission.P2M.Sol_8e5636e6d7c8433a91933fb2691bbbd0
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveAffineCharts
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Geometry.Equichordal
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexProjective_affine_analytic_atlas (n : ℕ) :
    ∃ e : Fin (n + 1) → OpenPartialHomeomorph (CP n) (Fin n → ℂ),
      (∀ i, ProjectiveAffineChartCharacterization n i (e i)) ∧
      (∀ p : CP n, ∃ i, p ∈ (e i).source) ∧
      (∀ i j, AnalyticOnNhd ℂ ((e j) ∘ (e i).symm)
        (((e i).symm.trans (e j)).source)) ∧
      ∃ C : ChartedSpace (Fin n → ℂ) (CP n),
        letI := C
        IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) ω (CP n) ∧
        C.atlas = Set.range e := by
  first
    | (revert n; exact @_root_.P2M_Sol_8e5636e6d7c8433a91933fb2691bbbd0.solution)
    | (revert n; exact no_implicit_lambda% _root_.P2M_Sol_8e5636e6d7c8433a91933fb2691bbbd0.solution)
    | (revert n; exact _root_.P2M_Sol_8e5636e6d7c8433a91933fb2691bbbd0.solution)
    | (apply _root_.P2M_Sol_8e5636e6d7c8433a91933fb2691bbbd0.solution <;> assumption)
    | exact _root_.P2M_Sol_8e5636e6d7c8433a91933fb2691bbbd0.solution
    | (intros; apply _root_.P2M_Sol_8e5636e6d7c8433a91933fb2691bbbd0.solution <;> assumption)
