import Submission.Definitions.Def_Geometry_Equichordal_FixedLineData

namespace Geometry.Equichordal

open Topology Filter Metric Set

structure HornRetraction (D : FixedLineHornData) where
  horn : Set (ℂ × ℂ)
  horn_open : IsOpen horn
  horn_subset : horn ⊆ D.tube
  inner_axis_subset : ∀ x ∈ D.inner, ((x : ℂ),0) ∈ horn
  horn_reflection : MapsTo affineReflectHorizontal horn horn
  forward : MapsTo D.T horn horn
  π : (ℂ × ℂ) → (ℂ × ℂ)
  π_differentiable : DifferentiableOn ℂ π horn
  π_analytic : AnalyticOnNhd ℂ π horn
  π_second_zero : ∀ z ∈ horn, (π z).2 = 0
  π_axis : ∀ x ∈ D.inner, π ((x : ℂ),0) = ((x : ℂ),0)
  π_invariant : Set.EqOn (π ∘ D.T) π horn
  π_reflection : ∀ z ∈ horn,
    π (affineReflectHorizontal z) = affineReflectHorizontal (π z)
  iterate_limit : ∀ z ∈ horn,
    Tendsto (fun n : ℕ => (D.T^[n]) z) atTop (𝓝 (π z))
  normal_geometric : ∀ z ∈ horn, ∀ n : ℕ,
    ‖((D.T^[n]) z).2‖ ≤ D.q' ^ n * ‖z.2‖
  derivative_limit : TendstoLocallyUniformlyOn
    (fun n z => fderiv ℂ (D.T^[n]) z) (fderiv ℂ π) atTop horn
  axis_derivative : ∀ x ∈ D.inner,
    (fderiv ℂ π ((x : ℂ),0) (1,0)).1 = 1

structure HornForwardData (D : FixedLineHornData) where
  horn : Set (ℂ × ℂ)
  horn_open : IsOpen horn
  horn_subset : horn ⊆ D.tube
  inner_axis_subset : ∀ x ∈ D.inner, ((x : ℂ), 0) ∈ horn
  axis_projection_mem : ∀ z ∈ horn, (z.1, 0) ∈ horn
  axis_fixed : ∀ z ∈ horn, D.T (z.1, 0) = (z.1, 0)
  normalRadius : ℝ
  normalRadius_pos : 0 < normalRadius
  normal_lt : ∀ z ∈ horn, ‖z.2‖ < normalRadius
  reflection : MapsTo affineReflectHorizontal horn horn
  forward : MapsTo D.T horn horn
  normal_geometric : ∀ z ∈ horn, ∀ n : ℕ,
    ‖((D.T^[n]) z).2‖ ≤ D.q' ^ n * ‖z.2‖

structure HornLimitData (D : FixedLineHornData) where
  forwardData : HornForwardData D
  π : (ℂ × ℂ) → (ℂ × ℂ)
  iterate_limit : ∀ z ∈ forwardData.horn,
    Tendsto (fun n : ℕ => (D.T^[n]) z) atTop (𝓝 (π z))
  iterate_uniform : TendstoUniformlyOn
    (fun n z => (D.T^[n]) z) π atTop forwardData.horn
  π_second_zero : ∀ z ∈ forwardData.horn, (π z).2 = 0
  π_axis : ∀ x ∈ D.inner, π ((x : ℂ), 0) = ((x : ℂ), 0)
  π_axis_projection : ∀ z ∈ forwardData.horn,
    π (z.1, 0) = (z.1, 0)
  π_invariant : Set.EqOn (π ∘ D.T) π forwardData.horn

end Geometry.Equichordal
