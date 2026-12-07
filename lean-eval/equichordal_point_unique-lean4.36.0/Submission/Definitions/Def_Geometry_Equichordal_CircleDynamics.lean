import Mathlib.Analysis.Complex.Circle

namespace Geometry.Equichordal

open Topology Filter Metric Set

structure CircleTwoFixedData where
  C : Type
  [topology : TopologicalSpace C]
  circle_equiv : Nonempty (C ≃ₜ Circle)
  T : C ≃ₜ C
  p : C
  q : C
  ne : p ≠ q
  fixed_iff : ∀ x, T x = x ↔ x = p ∨ x = q
  arc : Bool → Set C
  arc_open : ∀ ε, IsOpen (arc ε)
  arc_partition : {p,q}ᶜ = arc false ∪ arc true
  arc_disjoint : Disjoint (arc false) (arc true)
  arc_invariant : ∀ ε, MapsTo T (arc ε) (arc ε)
  arcParam : Bool → ℝ → C
  arcEquiv : ∀ ε, Set.Ioo (0 : ℝ) 1 ≃ₜ arc ε
  arcParam_eq : ∀ ε (t : Set.Ioo (0 : ℝ) 1),
    arcParam ε t.1 = arcEquiv ε t
  displacement_to_p : ∀ ε (x : C) (hx : x ∈ arc ε),
    ((arcEquiv ε).symm ⟨T x, arc_invariant ε hx⟩).1 <
      ((arcEquiv ε).symm ⟨x, hx⟩).1
  coordinate_zero_tends_p : ∀ ε,
    Tendsto (arcParam ε) (𝓝[Set.Ioi 0] 0) (𝓝 p)
  coordinate_one_tends_q : ∀ ε,
    Tendsto (arcParam ε) (𝓝[Set.Iio 1] 1) (𝓝 q)
attribute [instance] CircleTwoFixedData.topology


end Geometry.Equichordal
