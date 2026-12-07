import Submission.P2M.Sol_76b31451dfb24ec484d18cc2b0202148
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.DiscreteSubset

open Geometry.Equichordal Set Topology Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_normalized_matching_shift_extension (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {M : Type*} [TopologicalSpace M]
    (P : M → DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hPunique : ∀ a b : M, P a ∈ T.regularAffineLocus → P a = P b → a = b)
    (σ : M → M) (hσ : IsProperMap σ) (hσf : ∀ y, (σ ⁻¹' {y}).Finite)
    (hσP : ∀ y, P (σ y) = T.shift (P y))
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (π : X → M × M) (hπ : IsProperMap π) (hπf : ∀ y, (π ⁻¹' {y}).Finite)
    (e : OpenPartialHomeomorph X X)
    (hsource : IsDiscrete e.sourceᶜ) (htarget : IsDiscrete e.targetᶜ)
    (he : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e e.source)
    (hsourceOrd : ∀ x ∈ e.source, P (π x).2 ∈ T.regularAffineLocus)
    (htargetOrd : ∀ x ∈ e.target, P (π x).1 ∈ T.regularAffineLocus)
    (hrecip : ∀ x ∈ e.source,
      P (π (e x)).1 = T.shift (P (π x).1) ∧
      T.shift (P (π (e x)).2) = P (π x).2) :
    ∃! E : X ≃ₜ X,
      (EqOn E e e.source ∧ EqOn E.symm e.symm e.target ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω E ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω E.symm ∧
        (∀ x, (π (E x)).1 = σ (π x).1 ∧ σ (π (E x)).2 = (π x).2) ∧
        E '' e.sourceᶜ = e.targetᶜ) ∧
      (∀ x, P (π (E x)).1 = T.shift (P (π x).1) ∧
        T.shift (P (π (E x)).2) = P (π x).2) ∧
      (∀ (n : ℤ) (x : X),
        T.parameter (P (π ((E ^ n) x)).1) =
          (D.B.μ : ℂ) ^ n * T.parameter (P (π x).1) ∧
        T.parameter (P (π ((E ^ n) x)).2) =
          (D.B.μ : ℂ) ^ (-n) * T.parameter (P (π x).2)) ∧
      (∀ (n : ℤ) (x : X),
        T.parameter (P (π ((E ^ n) x)).1) * T.parameter (P (π ((E ^ n) x)).2) =
          T.parameter (P (π x).1) * T.parameter (P (π x).2)) ∧
      ∀ x, CartesianProjectiveRelation (cfg.b : ℂ)
        (T.phase (P (π x).1)) (T.phase (P (π (E x)).1)) := by
  first
    | (revert cfg D T M P hPunique σ hσ hσf hσP X π hπ hπf e hsource htarget he hsourceOrd htargetOrd hrecip; exact @_root_.P2M_Sol_76b31451dfb24ec484d18cc2b0202148.solution)
    | (revert cfg D T M P hPunique σ hσ hσf hσP X π hπ hπf e hsource htarget he hsourceOrd htargetOrd hrecip; exact no_implicit_lambda% _root_.P2M_Sol_76b31451dfb24ec484d18cc2b0202148.solution)
    | (revert cfg D T M P hPunique σ hσ hσf hσP X π hπ hπf e hsource htarget he hsourceOrd htargetOrd hrecip; exact _root_.P2M_Sol_76b31451dfb24ec484d18cc2b0202148.solution)
    | (apply _root_.P2M_Sol_76b31451dfb24ec484d18cc2b0202148.solution <;> assumption)
    | exact _root_.P2M_Sol_76b31451dfb24ec484d18cc2b0202148.solution
    | (intros; apply _root_.P2M_Sol_76b31451dfb24ec484d18cc2b0202148.solution <;> assumption)
