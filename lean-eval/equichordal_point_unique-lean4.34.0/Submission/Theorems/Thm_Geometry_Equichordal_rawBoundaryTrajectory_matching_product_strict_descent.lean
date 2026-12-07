import Submission.P2M.Sol_bd1282cd8e654363a04f59facfa7f11d
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_HorizontalConstantProductSpectrum
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Cardinality
open Geometry.Equichordal Set Topology Filter Function Metric
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_matching_product_strict_descent (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (P : X → (Fin 2 → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P)
    (hphase : HasLocalHolomorphicProjectiveLifts 2 (fun x => T.phase (P x 0)))
    (hs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => T.parameter (P x 0)))
    (hn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, T.parameter (P y 0) = T.parameter (P x 0))
    (hprod : IsLocallyConstant (fun x => T.parameter (P x 0) * T.parameter (P x 1)))
    (S : X ≃ₜ X) (hshift : ∀ x, P (S x) 0 = T.shift (P x 0))
    (hinv : ∀ x, T.parameter (P (S x) 0) * T.parameter (P (S x) 1) =
      T.parameter (P x 0) * T.parameter (P x 1))
    (J : CP2 → CP2) (hJi : Involutive J)
    (hJ : ∀ v : ℂ × ℂ, J (affineToCP2 v) = affineToCP2 (-v))
    (hmatch : ∀ x, T.phase (P x 0) = J (T.phase (P x 1)))
    (A : ℂ) (hA : A ≠ 0)
    (hmem : A ∈ range (fun x => T.parameter (P x 0) * T.parameter (P x 1))) :
    ∃ a : ℝ, a ∈ fanCharacteristicSet cfg.b ∧ 0 < a ∧
      a ≤ ((1 - 2 * cfg.b) / (1 + 2 * cfg.b)) *
        ((3 - 2 * cfg.b) / (3 + 2 * cfg.b)) ∧
      (a : ℂ) * A ∈ boundaryHorizontalConstantProductSpectrum D ∧
      (a : ℂ) * A ∈
        (fun y : DirectLimit (BoundaryAnchoredHistory D) T.transition ×
          DirectLimit (BoundaryAnchoredHistory D) T.transition =>
            T.parameter y.1 * T.parameter y.2) ''
        derivedSet {y | y.1 ∈ closure T.regularAffineLocus ∧
          y.2 ∈ closure T.regularAffineLocus ∧ T.phase y.1 = J (T.phase y.2)} := by
  first
    | (revert cfg D T X P hP hphase hs hn hprod S hshift hinv J hJi hJ hmatch A hA hmem; exact @_root_.P2M_Sol_bd1282cd8e654363a04f59facfa7f11d.solution)
    | (revert cfg D T X P hP hphase hs hn hprod S hshift hinv J hJi hJ hmatch A hA hmem; exact no_implicit_lambda% _root_.P2M_Sol_bd1282cd8e654363a04f59facfa7f11d.solution)
    | (revert cfg D T X P hP hphase hs hn hprod S hshift hinv J hJi hJ hmatch A hA hmem; exact _root_.P2M_Sol_bd1282cd8e654363a04f59facfa7f11d.solution)
    | (apply _root_.P2M_Sol_bd1282cd8e654363a04f59facfa7f11d.solution <;> assumption)
    | exact _root_.P2M_Sol_bd1282cd8e654363a04f59facfa7f11d.solution
    | (intros; apply _root_.P2M_Sol_bd1282cd8e654363a04f59facfa7f11d.solution <;> assumption)
