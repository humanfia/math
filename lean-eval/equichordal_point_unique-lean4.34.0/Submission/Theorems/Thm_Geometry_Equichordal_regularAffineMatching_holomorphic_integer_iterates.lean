import Submission.P2M.Sol_a931e2c3589e4a828c65c875553b3259
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineMatching
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic.Ring

open Geometry.Equichordal Set Topology Filter
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.regularAffineMatching_holomorphic_integer_iterates (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    [ChartedSpace ℂ T.regularAffineLocus]
    [IsManifold 𝓘(ℂ, ℂ) ω T.regularAffineLocus]
    (hcharts : ∀ u, (chartAt ℂ u : T.regularAffineLocus → ℂ) =
      fun v => T.parameter v.val)
    (hparameter : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun u : T.regularAffineLocus => T.parameter u.val))
    (S : T.RegularAffineMatching ≃ₜ T.RegularAffineMatching)
    (hS : ∀ x,
      T.parameter (S x).val.1.val = (D.B.μ : ℂ) * T.parameter x.val.1.val ∧
      T.parameter (S x).val.2.val = (D.B.μ : ℂ)⁻¹ * T.parameter x.val.2.val)
    (hSi : ∀ x,
      T.parameter (S.symm x).val.1.val = (D.B.μ : ℂ)⁻¹ * T.parameter x.val.1.val ∧
      T.parameter (S.symm x).val.2.val = (D.B.μ : ℂ) * T.parameter x.val.2.val)
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X]
    (F : X → T.RegularAffineMatching) (hF : Continuous F)
    (h₁ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (F x).val.1))
    (h₂ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (F x).val.2)) :
    ∀ n : ℤ,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => ((S ^ n) (F x)).val.1) ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => ((S ^ n) (F x)).val.2) ∧
      (∀ x,
        T.parameter ((S ^ n) (F x)).val.1.val =
          (D.B.μ : ℂ) ^ n * T.parameter (F x).val.1.val ∧
        T.parameter ((S ^ n) (F x)).val.2.val =
          (D.B.μ : ℂ) ^ (-n) * T.parameter (F x).val.2.val) ∧
      ∀ x,
        T.parameter ((S ^ n) (F x)).val.1.val *
          T.parameter ((S ^ n) (F x)).val.2.val =
        T.parameter (F x).val.1.val * T.parameter (F x).val.2.val := by
  first
    | (revert cfg D T hcharts hparameter S hS hSi X F hF h₁ h₂; exact @_root_.P2M_Sol_a931e2c3589e4a828c65c875553b3259.solution)
    | (revert cfg D T hcharts hparameter S hS hSi X F hF h₁ h₂; exact no_implicit_lambda% _root_.P2M_Sol_a931e2c3589e4a828c65c875553b3259.solution)
    | (revert cfg D T hcharts hparameter S hS hSi X F hF h₁ h₂; exact _root_.P2M_Sol_a931e2c3589e4a828c65c875553b3259.solution)
    | (apply _root_.P2M_Sol_a931e2c3589e4a828c65c875553b3259.solution <;> assumption)
    | exact _root_.P2M_Sol_a931e2c3589e4a828c65c875553b3259.solution
    | (intros; apply _root_.P2M_Sol_a931e2c3589e4a828c65c875553b3259.solution <;> assumption)
