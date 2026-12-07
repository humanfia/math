import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace Geometry.Equichordal

open Topology Filter Metric Set

def affineReflectHorizontal (z : (ℂ × ℂ)) : (ℂ × ℂ) :=
  (z.1, -z.2)

def HornValueRemainderBound (T : (ℂ × ℂ) → (ℂ × ℂ))
    (tube : Set (ℂ × ℂ)) (Cx Cy : ℝ) : Prop :=
  ∀ z ∈ tube,
    ‖(T z).1 - z.1‖ ≤ Cx * ‖z.2‖^2 ∧
    ‖(T z).2 - (fderiv ℂ T (z.1,(0 : ℂ)) ((0 : ℂ),z.2)).2‖ ≤
      Cy * ‖z.2‖^3

def HornDerivativeRemainderBound (T : (ℂ × ℂ) → (ℂ × ℂ))
    (tube : Set (ℂ × ℂ)) (C : ℝ) : Prop :=
  ∀ z ∈ tube,
    ‖fderiv ℂ T z - fderiv ℂ T (z.1,(0 : ℂ))‖ ≤ C * ‖z.2‖

structure FixedLineHornData where
  outer : Set ℝ
  outer_open : IsOpen outer
  inner : Set ℝ
  inner_compact : IsCompact inner
  inner_nonempty : inner.Nonempty
  inner_subset_outer : inner ⊆ interior outer
  T : (ℂ × ℂ) → (ℂ × ℂ)
  tube : Set (ℂ × ℂ)
  tube_open : IsOpen tube
  axis_outer_subset_tube : {z : (ℂ × ℂ) | z.2 = 0 ∧ z.1.re ∈ outer ∧
    z.1.im = 0} ⊆ tube
  reflected_maps_tube : MapsTo (fun z : (ℂ × ℂ) => (z.1,-z.2)) tube tube
  analytic_T : AnalyticOnNhd ℂ T tube
  fixes_axis : ∀ x ∈ outer, T ((x : ℂ),0) = ((x : ℂ),0)
  reflection : ∀ z ∈ tube, T (z.1,-z.2) = ((T z).1,-(T z).2)
  q : ℝ
  q' : ℝ
  Cx : ℝ
  Cy : ℝ
  remainder_constants_nonnegative : 0 ≤ Cx ∧ 0 ≤ Cy
  q_bounds : 0 ≤ q ∧ q < q' ∧ q' < 1
  normal_bound : ∀ x ∈ outer,
    ‖fderiv ℂ T ((x : ℂ),0) (0,1)‖ ≤ q
  value_remainder_bound : HornValueRemainderBound T tube Cx Cy
  derivative_remainder_bound : HornDerivativeRemainderBound T tube (Cx+Cy)

structure FixedLineAnalyticInput where
  outer : Set ℝ
  outer_open : IsOpen outer
  inner : Set ℝ
  inner_compact : IsCompact inner
  inner_nonempty : inner.Nonempty
  inner_subset_outer : inner ⊆ interior outer
  T : (ℂ × ℂ) → (ℂ × ℂ)
  tube : Set (ℂ × ℂ)
  tube_open : IsOpen tube
  axis_outer_subset_tube : {z : (ℂ × ℂ) |
    z.2 = 0 ∧ z.1.re ∈ outer ∧ z.1.im = 0} ⊆ tube
  analytic_T : AnalyticOnNhd ℂ T tube
  fixes_axis : ∀ x ∈ outer, T ((x : ℂ),0) = ((x : ℂ),0)
  reflection : ∀ z ∈ tube, T (z.1,-z.2) = ((T z).1,-(T z).2)
  q : ℝ
  q_bounds : 0 ≤ q ∧ q < 1
  normal_bound : ∀ x ∈ outer,
    ‖fderiv ℂ T ((x : ℂ),0) (0,1)‖ ≤ q

end Geometry.Equichordal
