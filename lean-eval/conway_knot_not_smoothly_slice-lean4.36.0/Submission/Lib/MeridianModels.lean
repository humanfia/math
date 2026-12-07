-- Adapted from: here:o051
import Submission.Lib.MarkedHandles

/-! Floor and handle coordinates for cancellation along a single meridian fiber. -/

namespace Submission.Lib.MeridianModels

open Set LeanEval.KnotTheory KnotTrace
open MarkedHandles (tubeImage redCircle carved)
open scoped ContDiff

abbrev Tube := Plane × Plane → R3

/-- The standard disk is crossed by a straight interval of blue, with room to move
its rim and cap inside the radius-two ball. -/
structure AxialPassage (J : Bool → Knot) : Prop where
  disjoint : Disjoint (range (J false).curve) (range (J true).curve)
  crossing : range (J false).curve ∩ Metric.closedBall 0 2 =
    range (fun z : ℝ => BraidClosure.mkR3 0 0 z) ∩ Metric.closedBall 0 2
  survivor : Disjoint (range (J true).curve) (Metric.closedBall 0 2)

/-- Reduce only the normal fiber coordinates of an attaching tube. -/
noncomputable def narrow (k : ℝ) (t : Tube) : Tube := fun p => t (p.1, k • p.2)

/-- A height-preserving narrowing in the floor collar, turned off at cap depth. -/
structure Compression (t : Tube) (k : ℝ) where
  map : FourSpace ≃ₜ FourSpace
  smooth : ContDiff ℝ ∞ map
  smooth_inv : ContDiff ℝ ∞ map.symm
  height : ∀ a, (map a).2 = a.2
  deep : ∀ a, a.2 ≤ -2 → map a = a
  outside : ∀ a, a.1 ∉ tubeImage t → map a = a
  collar : ∀ p ∈ overlap, map (attach t p) = attach (narrow k t) p

/-- A closed tube containing a neighborhood of the radius-7/4 meridian. -/
def outerTube (t : Tube) : Set R3 := t '' (circle1 ×ˢ {v | radius v ≤ 15/8})

/-- Carve the collared fiber disk of radius 7/4 at angle u. -/
def fiberCarved (t : Tube) (u : Plane) : Set FourSpace :=
  let fiber := fun v : Plane => t (u, v)
  let rim := fiber '' {v | radius v = 7/4}
  let cap := fiber '' {v | radius v ≤ 7/4}
  zeroHandle \ ((rim ×ˢ Ici (-2)) ∪ (cap ×ˢ {(-2 : ℝ)}))

/-- Move the standard drill to the blue fiber drill, fixing both attaching collars. -/
structure Placement (q : Bool → Tube) (u : Plane) where
  coord : OpenPartialHomeomorph FourSpace FourSpace
  source : coord.source = carved
  target : coord.target = fiberCarved (q false) u
  smooth : ContDiffOn ℝ ∞ coord coord.source
  smooth_inv : ContDiffOn ℝ ∞ coord.symm coord.target
  apart : Disjoint (outerTube (q false)) (tubeImage (q true))
  clear : ∀ i, Disjoint (tubeImage (q i)) redCircle
  collar : ∀ i p, p ∈ overlap → coord (attach (q i) p) = attach (q i) p

/-- Fill a fiber-carved floor and its killed handle inside the ordinary open
zero-handle. The floor outside the enlarged attaching tube stays fixed. -/
structure FiberCancellation (t : Tube) (u : Plane) where
  floorChart : OpenPartialHomeomorph FourSpace FourSpace
  handleChart : OpenPartialHomeomorph (Plane × Plane) FourSpace
  floor_source : floorChart.source = fiberCarved t u
  handle_source : handleChart.source = twoHandle
  cover : zeroHandle = floorChart.target ∪ handleChart.target
  floor_smooth : ContDiffOn ℝ ∞ floorChart floorChart.source
  floor_smooth_inv : ContDiffOn ℝ ∞ floorChart.symm floorChart.target
  handle_smooth : ContDiffOn ℝ ∞ handleChart handleChart.source
  handle_smooth_inv : ContDiffOn ℝ ∞ handleChart.symm handleChart.target
  meet : ∀ a ∈ fiberCarved t u, ∀ p ∈ twoHandle,
    floorChart a = handleChart p ↔ p ∈ overlap ∧ a = attach t p
  outside : ∀ a ∈ fiberCarved t u, a.1 ∉ outerTube t → floorChart a = a

end Submission.Lib.MeridianModels
