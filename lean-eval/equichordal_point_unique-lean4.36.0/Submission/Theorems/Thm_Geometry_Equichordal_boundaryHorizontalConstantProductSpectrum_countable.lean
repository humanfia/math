import Submission.P2M.Sol_88d1e188e8984f61923dda7da3ac9f7d
import Submission.Definitions.Def_Geometry_Equichordal_HorizontalConstantProductSpectrum
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics

open Geometry.Equichordal Set Metric Filter Topology Function IsManifold
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryHorizontalConstantProductSpectrum_countable (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) :
    (boundaryHorizontalConstantProductSpectrum D).Countable ∧
      ∃ E : Set ℂ, E.Countable ∧ 0 ∈ E ∧
        ∀ (n : ℕ) (c : ℂ) (a : ℝ) (K : Set ℂ),
          a ∈ fanCharacteristicSet cfg.b → a ≠ 0 → ¬ K.Countable →
          (∀ z ∈ K, ∃ w : ball (0 : ℂ) D.r × ball (0 : ℂ) D.r,
            w ∈ boundaryHorizontalEndpointMatches D n ∧ w.1.val = z ∧
            w.1.val * w.2.val / (D.B.μ : ℂ) ^ n = (a : ℂ) * c) → c ∈ E := by
  first
    | (revert cfg D; exact @_root_.P2M_Sol_88d1e188e8984f61923dda7da3ac9f7d.solution)
    | (revert cfg D; exact no_implicit_lambda% _root_.P2M_Sol_88d1e188e8984f61923dda7da3ac9f7d.solution)
    | (revert cfg D; exact _root_.P2M_Sol_88d1e188e8984f61923dda7da3ac9f7d.solution)
    | (apply _root_.P2M_Sol_88d1e188e8984f61923dda7da3ac9f7d.solution <;> assumption)
    | exact _root_.P2M_Sol_88d1e188e8984f61923dda7da3ac9f7d.solution
    | (intros; apply _root_.P2M_Sol_88d1e188e8984f61923dda7da3ac9f7d.solution <;> assumption)
