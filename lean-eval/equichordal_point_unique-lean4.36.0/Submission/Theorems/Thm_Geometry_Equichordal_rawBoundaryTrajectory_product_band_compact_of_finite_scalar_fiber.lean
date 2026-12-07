import Submission.P2M.Sol_55539feb87604cd0ba09d71a1291eeae
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
open Geometry.Equichordal Set Filter Topology Metric Function TopologicalSpace
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_product_band_compact_of_finite_scalar_fiber (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (P : X → (Fin 2 → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P)
    (hs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => T.parameter (P x 0)))
    (hn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, T.parameter (P y 0) = T.parameter (P x 0))
    (hprod : IsLocallyConstant (fun x => T.parameter (P x 0) * T.parameter (P x 1)))
    (A z : ℂ) (hz : z ≠ 0)
    (hfinite : {x | T.parameter (P x 0) * T.parameter (P x 1) = A ∧
      T.parameter (P x 0) = z}.Finite)
    (a b : ℝ) (ha : 0 < a) :
    IsCompact {x | T.parameter (P x 0) * T.parameter (P x 1) = A ∧
      a ≤ ‖T.parameter (P x 0)‖ ∧ ‖T.parameter (P x 0)‖ ≤ b} := by
  first
    | (revert cfg D T X P hP hs hn hprod A z hz hfinite a b ha; exact @_root_.P2M_Sol_55539feb87604cd0ba09d71a1291eeae.solution)
    | (revert cfg D T X P hP hs hn hprod A z hz hfinite a b ha; exact no_implicit_lambda% _root_.P2M_Sol_55539feb87604cd0ba09d71a1291eeae.solution)
    | (revert cfg D T X P hP hs hn hprod A z hz hfinite a b ha; exact _root_.P2M_Sol_55539feb87604cd0ba09d71a1291eeae.solution)
    | (apply _root_.P2M_Sol_55539feb87604cd0ba09d71a1291eeae.solution <;> assumption)
    | exact _root_.P2M_Sol_55539feb87604cd0ba09d71a1291eeae.solution
    | (intros; apply _root_.P2M_Sol_55539feb87604cd0ba09d71a1291eeae.solution <;> assumption)
