import Submission.P2M.Sol_bc3da10776054b76b4ea57b1ad468d89
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineMatching
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.LieGroup
open Geometry.Equichordal Filter Topology Set Function TopologicalSpace
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_normalized_matching_regular_shift (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {M X : Type*}
    [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (P : M → DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hP : Continuous P)
    (eM : (P ⁻¹' T.regularAffineLocus) ≃ₜ T.regularAffineLocus)
    (heM : ∀ x, (eM x).val = P x.val)
    (hq : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.parameter ∘ P))
    (hqo : IsOpenMap (T.parameter ∘ P))
    (hphaseN : ∀ x, ¬ ∀ᶠ y in 𝓝 x, T.phase (P y) = T.phase (P x))
    (J : CP2 ≃ₜ CP2)
    (hJ : ∀ p : ℂ × ℂ, J (affineToCP2 p) = affineToCP2 (-p))
    (π : X → M × M)
    (hπ : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π)
    (hproper : IsProperMap π) (hfinite : ∀ y, (π ⁻¹' {y}).Finite)
    (hlocal : ∀ x, ∃ V ∈ 𝓝 x, InjOn π V)
    (hsep : Injective (pointedImageGerm π))
    (hrange : range π = {p | T.phase (P p.1) = J (T.phase (P p.2)) ∧
      Filter.map (T.phase ∘ P) (𝓝 p.1) =
        Filter.map (J ∘ T.phase ∘ P) (𝓝 p.2)})
    (hfst : IsOpenMap (fun x => (π x).1))
    (hG : IsOpen {x | P (π x).1 ∈ T.regularAffineLocus ∧
      P (π x).2 ∈ T.regularAffineLocus}) :
    let G : Set X := {x | P (π x).1 ∈ T.regularAffineLocus ∧
      P (π x).2 ∈ T.regularAffineLocus}
    ∃ e : OpenPartialHomeomorph X X,
      e.source = G ∧ e.target = G ∧
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e G ∧
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm G ∧
      (∀ x ∈ G, P (π (e x)).1 = T.shift (P (π x).1) ∧
        T.shift (P (π (e x)).2) = P (π x).2) ∧
      (∀ x ∈ G, T.shift (P (π (e.symm x)).1) = P (π x).1 ∧
        P (π (e.symm x)).2 = T.shift (P (π x).2)) ∧
      (∀ x ∈ G,
        T.parameter (P (π (e x)).1) = (D.B.μ : ℂ) * T.parameter (P (π x).1) ∧
        T.parameter (P (π (e x)).2) = (D.B.μ : ℂ)⁻¹ * T.parameter (P (π x).2)) ∧
      ∀ x ∈ G,
        T.parameter (P (π (e.symm x)).1) = (D.B.μ : ℂ)⁻¹ * T.parameter (P (π x).1) ∧
        T.parameter (P (π (e.symm x)).2) = (D.B.μ : ℂ) * T.parameter (P (π x).2) := by
  first
    | (revert cfg D T M X P hP eM heM hq hqo hphaseN J hJ π hπ hproper hfinite hlocal hsep hrange hfst hG; exact @_root_.P2M_Sol_bc3da10776054b76b4ea57b1ad468d89.solution)
    | (revert cfg D T M X P hP eM heM hq hqo hphaseN J hJ π hπ hproper hfinite hlocal hsep hrange hfst hG; exact no_implicit_lambda% _root_.P2M_Sol_bc3da10776054b76b4ea57b1ad468d89.solution)
    | (revert cfg D T M X P hP eM heM hq hqo hphaseN J hJ π hπ hproper hfinite hlocal hsep hrange hfst hG; exact _root_.P2M_Sol_bc3da10776054b76b4ea57b1ad468d89.solution)
    | (apply _root_.P2M_Sol_bc3da10776054b76b4ea57b1ad468d89.solution <;> assumption)
    | exact _root_.P2M_Sol_bc3da10776054b76b4ea57b1ad468d89.solution
    | (intros; apply _root_.P2M_Sol_bc3da10776054b76b4ea57b1ad468d89.solution <;> assumption)
