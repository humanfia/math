import Submission.P2M.Sol_a23d353f716343b2ac901e2734a05625
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_HorizontalConstantProductSpectrum
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Mathlib.Topology.Sequences
import Mathlib.Topology.DerivedSet

open Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_escaping_reciprocal_family_strict_descent (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    let ν := ((1 - 2 * cfg.b) / (1 + 2 * cfg.b)) *
      ((3 - 2 * cfg.b) / (3 + 2 * cfg.b))
    ∃ r : ℝ, 0 < r ∧ r < D.r ∧
      ∀ {X : Type*} [TopologicalSpace X]
        (P : X → DirectLimit (BoundaryAnchoredHistory D) T.transition ×
          DirectLimit (BoundaryAnchoredHistory D) T.transition), IsProperMap P →
      ∀ (N : ℕ) (S : Set ℂ) (c : ℂ), ¬ S.Countable → c ≠ 0 →
      ∀ (J : CP2 → CP2),
        (∀ v : ℂ × ℂ, J (affineToCP2 v) = affineToCP2 (-v)) →
      ∀ x : ℂ → ℕ → X,
        (∀ z ∈ S, ∀ n, ‖T.parameter (P (x z n)).1‖ ≤ r ∧
          ‖T.parameter (P (x z n)).2‖ ≤ r) →
        (∀ z ∈ S, Tendsto
          (fun n => (T.parameter (P (x z n)).1, T.parameter (P (x z n)).2))
          atTop (𝓝 (z, (D.B.μ : ℂ)^N * c / z))) →
        (∀ z ∈ S, ∀ K : Set X, IsCompact K → ∀ᶠ n in atTop, x z n ∉ K) →
        (∀ z ∈ S, ∀ n, ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
          H.val 0 = J (T.phase (P (x z n)).1) ∧
          H.val (Fin.last N) = T.phase (P (x z n)).2) →
        ∃ a : ℝ, a ∈ fanCharacteristicSet cfg.b ∧ 0 < a ∧ a ≤ ν ∧
          (a : ℂ) * c ∈ boundaryHorizontalConstantProductSpectrum D ∧
          (a : ℂ) * c ∈
            (fun y : DirectLimit (BoundaryAnchoredHistory D) T.transition ×
              DirectLimit (BoundaryAnchoredHistory D) T.transition =>
                T.parameter y.1 * T.parameter y.2) ''
            derivedSet {y | y.1 ∈ closure T.regularAffineLocus ∧
              y.2 ∈ closure T.regularAffineLocus ∧ T.phase y.1 = J (T.phase y.2)} := by
  first
    | (revert cfg D T; exact @_root_.P2M_Sol_a23d353f716343b2ac901e2734a05625.solution)
    | (revert cfg D T; exact no_implicit_lambda% _root_.P2M_Sol_a23d353f716343b2ac901e2734a05625.solution)
    | (revert cfg D T; exact _root_.P2M_Sol_a23d353f716343b2ac901e2734a05625.solution)
    | (apply _root_.P2M_Sol_a23d353f716343b2ac901e2734a05625.solution <;> assumption)
    | exact _root_.P2M_Sol_a23d353f716343b2ac901e2734a05625.solution
    | (intros; apply _root_.P2M_Sol_a23d353f716343b2ac901e2734a05625.solution <;> assumption)
