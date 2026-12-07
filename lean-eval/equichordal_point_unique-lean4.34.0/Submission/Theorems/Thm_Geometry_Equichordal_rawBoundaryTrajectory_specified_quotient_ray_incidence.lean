import Submission.P2M.Sol_6481c761a99246029d73384a97f2d104
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Submission.Definitions.Def_Geometry_Equichordal_FanEndpointProducts
import Submission.Definitions.Def_Geometry_Equichordal_ComplexScaling
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
open Geometry.Equichordal Filter Topology Set Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_specified_quotient_ray_incidence (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {X Q : Type*} [TopologicalSpace X] [T3Space X] [Nonempty X]
    [TopologicalSpace Q] [T2Space Q]
    [T2Space (ComplexScalingQuotient D.B.μ D.B.μ_mem.1.ne')]
    [CompactSpace (ComplexScalingQuotient D.B.μ D.B.μ_mem.1.ne')]
    [SecondCountableTopology (ComplexScalingQuotient D.B.μ D.B.μ_mem.1.ne')]
    (P : X → (Fin 2 → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P)
    (hfiber : ∀ v : Fin 2 → ℂ, IsDiscrete {x | ∀ i, T.parameter (P x i) = v i})
    (J : CP2 → CP2) (hJ : ∀ w : ℂ × ℂ, J (affineToCP2 w) = affineToCP2 (-w))
    (hmatch : ∀ x, T.phase (P x 1) = J (T.phase (P x 0)))
    (hs0 : ∀ x, T.parameter (P x 0) ≠ 0)
    (q : X → Q) (hq : Continuous q)
    (τ : Q → ComplexScalingQuotient D.B.μ D.B.μ_mem.1.ne') (hτ : Continuous τ)
    (hρ : IsLocalHomeomorph (complexScalingProjection D.B.μ D.B.μ_mem.1.ne'))
    (hρsurj : Surjective (complexScalingProjection D.B.μ D.B.μ_mem.1.ne'))
    (e : X ≃ₜ {v : Q × ℂˣ // τ v.1 = complexScalingProjection D.B.μ D.B.μ_mem.1.ne' v.2})
    (he : ∀ x, (e x).val = (q x, Units.mk0 (T.parameter (P x 0)) (hs0 x)))
    (g : Q → ℂ) (hg : Continuous g)
    (hprod : ∀ x, g (q x) = T.parameter (P x 0) * T.parameter (P x 1))
    (F : ℝ → Q) (hF : ∀ᶠ t in atTop, ContinuousAt F t)
    (c : ℂ) (hc : Tendsto (g ∘ F) atTop (𝓝 c))
    (hno : ∀ y : Q, ¬ Tendsto F atTop (𝓝 y)) :
    ∀ R : ℝ, 0 < R → ∃ (N : ℕ) (a : ℝ) (U V : List Bool),
      0 < N ∧ a ∈ fanCharacteristicSet cfg.b ∧ 0 < a ∧ a ≤ 1 ∧
      ¬ {z : ℂ | z ≠ 0 ∧ ‖z‖ < R ∧
        ‖(D.B.μ : ℂ)^N * (a : ℂ) * c / z‖ < R ∧
        ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
          H.val 0 = affineToCP2 (-boundaryFanPhase D U z) ∧
          H.val (Fin.last N) = affineToCP2
            (boundaryFanPhase D V ((D.B.μ : ℂ)^N * (a : ℂ) * c / z))}.Countable := by
  first
    | (revert cfg D T X Q P hP hfiber J hJ hmatch hs0 q hq τ hτ hρ hρsurj e he g hg hprod F hF c hc hno; exact @_root_.P2M_Sol_6481c761a99246029d73384a97f2d104.solution)
    | (revert cfg D T X Q P hP hfiber J hJ hmatch hs0 q hq τ hτ hρ hρsurj e he g hg hprod F hF c hc hno; exact no_implicit_lambda% _root_.P2M_Sol_6481c761a99246029d73384a97f2d104.solution)
    | (revert cfg D T X Q P hP hfiber J hJ hmatch hs0 q hq τ hτ hρ hρsurj e he g hg hprod F hF c hc hno; exact _root_.P2M_Sol_6481c761a99246029d73384a97f2d104.solution)
    | (apply _root_.P2M_Sol_6481c761a99246029d73384a97f2d104.solution <;> assumption)
    | exact _root_.P2M_Sol_6481c761a99246029d73384a97f2d104.solution
    | (intros; apply _root_.P2M_Sol_6481c761a99246029d73384a97f2d104.solution <;> assumption)
