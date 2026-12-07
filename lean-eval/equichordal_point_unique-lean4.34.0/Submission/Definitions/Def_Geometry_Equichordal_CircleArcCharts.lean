import Mathlib.Analysis.Complex.Circle

namespace Geometry.Equichordal

open Topology Filter Metric Set

/-- A circle split into two open arcs, each continuously parametrized from `p` to `q`. -/
structure CircleArcCharts {C : Type} [TopologicalSpace C] (p q : C) where
  circle_equiv : Nonempty (C ≃ₜ Circle)
  ne : p ≠ q
  arc : Bool → Set C
  arc_open : ∀ ε, IsOpen (arc ε)
  arc_partition : {p, q}ᶜ = arc false ∪ arc true
  arc_disjoint : Disjoint (arc false) (arc true)
  arcEquiv : ∀ ε, Set.Ioo (0 : ℝ) 1 ≃ₜ arc ε
  param : Bool → ℝ → C
  param_eq : ∀ ε (t : Set.Ioo (0 : ℝ) 1), param ε t.1 = (arcEquiv ε t).1
  continuous_param : ∀ ε, Continuous (param ε)
  param_zero : ∀ ε, param ε 0 = p
  param_one : ∀ ε, param ε 1 = q

end Geometry.Equichordal
