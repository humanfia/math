import Submission.P2M.Sol_6649b908d67f44db9bd9fc669067d32d
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic

open Geometry.Equichordal Topology Filter Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.meromorphic_at_infinity_cartesian_germ_obstruction (μ b : ℝ) (x y : ℂ → ℂ)
    (hb : b ∈ Ioo 0 (1 / 2))
    (hμeq : μ = (1 - 2 * b) / (1 + 2 * b))
    (hs : Meromorphic (fun z => y z / (x z - (b : ℂ))))
    (hsi : MeromorphicAt (fun z => y z⁻¹ / (x z⁻¹ - (b : ℂ))) 0)
    (hxne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), x z ≠ (b : ℂ))
    (hyne : ∃ᶠ z in 𝓝[≠] (0 : ℂ), y z ≠ 0)
    (hrel : ∀ᶠ z in 𝓝[≠] (0 : ℂ), CartesianAffineRelation (b : ℂ)
      (x z, y z) (x ((μ : ℂ) * z), y ((μ : ℂ) * z))) : False := by
  first
    | (revert μ b x y hb hμeq hs hsi hxne hyne hrel; exact @_root_.P2M_Sol_6649b908d67f44db9bd9fc669067d32d.solution)
    | (revert μ b x y hb hμeq hs hsi hxne hyne hrel; exact no_implicit_lambda% _root_.P2M_Sol_6649b908d67f44db9bd9fc669067d32d.solution)
    | (revert μ b x y hb hμeq hs hsi hxne hyne hrel; exact _root_.P2M_Sol_6649b908d67f44db9bd9fc669067d32d.solution)
    | (apply _root_.P2M_Sol_6649b908d67f44db9bd9fc669067d32d.solution <;> assumption)
    | exact _root_.P2M_Sol_6649b908d67f44db9bd9fc669067d32d.solution
    | (intros; apply _root_.P2M_Sol_6649b908d67f44db9bd9fc669067d32d.solution <;> assumption)
