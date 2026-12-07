import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlip
import Submission.Definitions.Def_Geometry_Equichordal_HornRetractionData

namespace Geometry.Equichordal

open LeanEval.Geometry.Equichordal
open Topology Filter Metric Set

noncomputable def reflectHorizontal (p : Plane) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0, -p 1]

noncomputable def realifyPoint (z : AffinePoint) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.1.re, z.2.re]

structure FixedLineFibreData
    (D : FixedLineHornData) (R : HornRetraction D) (x : ℂ) where
  Γ : ℂ → AffinePoint
  analytic : AnalyticAt ℂ Γ 0
  center : Γ 0 = (x, 0)
  second : Γ =ᶠ[𝓝 0] fun t ↦ ((Γ t).1, t)
  local_inverse : ∀ᶠ z in 𝓝 (x, 0),
    (R.π z).1 = x ↔ Γ z.2 = z
  map_fibre : Filter.map Γ (𝓝 0) =
    𝓝[{z | z ∈ R.horn ∧ R.π z = (x, 0)}] (x, 0)

def StrongBoundaryGermAt
    (D : FixedLineHornData) (R : HornRetraction D)
    (C : Set Plane) (p : Plane) (x : ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → Plane, ∃ Γ : ℂ → AffinePoint,
    AnalyticAt ℝ γ 0 ∧ γ 0 = p ∧
    AnalyticOnNhd ℂ Γ (Metric.ball 0 ε) ∧ Γ 0 = (x,0) ∧
    Filter.map γ (𝓝 0) = 𝓝[C] p ∧
    (∀ t : ℝ, (t : ℂ) ∈ Metric.ball 0 ε →
      Γ t = complexifyPoint (γ t)) ∧
    Filter.map Γ (𝓝 0) =
      𝓝[{z | z ∈ R.horn ∧ R.π z = (x,0)}] (x,0) ∧
    ∀ᶠ q in 𝓝[C] p, reflectHorizontal q ∈ C


end Geometry.Equichordal
