import Submission.P2M.Sol_fe14409616de41869dcef4171cb74eb2
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.IsLocalHomeomorph

open Geometry.Equichordal Set Topology Filter
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_regularAffineLocus_complex_manifold (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    Nonempty T.regularAffineLocus ∧ T2Space T.regularAffineLocus ∧
      SecondCountableTopology T.regularAffineLocus ∧
      ∃ c : ChartedSpace ℂ T.regularAffineLocus,
        (∀ x, (c.chartAt x : T.regularAffineLocus → ℂ) =
          fun u => T.parameter u.val) ∧
        (letI := c;
          IsManifold 𝓘(ℂ, ℂ) ω T.regularAffineLocus ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
            (fun u : T.regularAffineLocus => T.parameter u.val) ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ω T.regularAffinePhase ∧
          IsLocallyInjective T.regularAffinePhase ∧
          (∀ u, ¬ ∀ᶠ v in 𝓝 u, T.regularAffinePhase v = T.regularAffinePhase u) ∧
          (∀ u, affineToCP2 (T.regularAffinePhase u) = T.phase u.val) ∧
          ∃ s : T.regularAffineLocus → T.regularAffineLocus,
            (∀ u, (s u).val = T.shift u.val) ∧ IsLocalHomeomorph s ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω s ∧
            (∀ u, T.parameter (s u).val = (D.B.μ : ℂ) * T.parameter u.val) ∧
            ∀ u, CartesianAffineRelation (cfg.b : ℂ)
              (T.regularAffinePhase u) (T.regularAffinePhase (s u))) := by
  first
    | (revert cfg D T; exact @_root_.P2M_Sol_fe14409616de41869dcef4171cb74eb2.solution)
    | (revert cfg D T; exact no_implicit_lambda% _root_.P2M_Sol_fe14409616de41869dcef4171cb74eb2.solution)
    | (revert cfg D T; exact _root_.P2M_Sol_fe14409616de41869dcef4171cb74eb2.solution)
    | (apply _root_.P2M_Sol_fe14409616de41869dcef4171cb74eb2.solution <;> assumption)
    | exact _root_.P2M_Sol_fe14409616de41869dcef4171cb74eb2.solution
    | (intros; apply _root_.P2M_Sol_fe14409616de41869dcef4171cb74eb2.solution <;> assumption)
