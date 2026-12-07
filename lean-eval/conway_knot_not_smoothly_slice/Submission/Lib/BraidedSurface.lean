import Submission.Lib.RibbonSurface

/-! Smooth simple branched covers of the disk and their embeddings in a bidisk. -/

namespace Submission.Lib.BraidedSurface

open LeanEval.KnotTheory Submission.Lib.RibbonSurface
open scoped Topology

/-- In local real coordinates on the source and base the projection is a complex square. -/
def SimpleAt (p : Plane → ℂ) (a : Plane) : Prop :=
  ∃ (u : Plane → ℂ) (v : ℂ → ℂ),
    ContDiffAt ℝ 1 u a ∧ Function.Bijective (fderiv ℝ u a) ∧
    ContDiffAt ℝ 1 v (p a) ∧ Function.Bijective (fderiv ℝ v (p a)) ∧
    u a = 0 ∧ v (p a) = 0 ∧ ∀ᶠ x in 𝓝 a, v (p x) = (u x) ^ 2

/-- Positive Jacobian with respect to the plane orientation and the complex orientation. -/
def PositiveAt (p : Plane → ℂ) (a : Plane) : Prop :=
  let A := fderiv ℝ p a
  0 < (A (1, 0)).re * (A (0, 1)).im - (A (0, 1)).re * (A (1, 0)).im

/-- A degree-n disk projection of the disk with d holes. The only singularities
are interior square branches with pairwise distinct values. -/
structure Projection (d n : ℕ) where
  base : Plane → ℂ
  ramification : Finset Plane
  smooth : ContDiff ℝ (⊤ : ℕ∞) base
  toDisk : ∀ a ∈ domain d, ‖base a‖ ≤ 1
  boundary : ∀ a ∈ domain d, ‖base a‖ = 1 ↔ a ∈ rim d
  interiorPoints : ∀ a ∈ ramification, a ∈ domain d ∧ a ∉ rim d
  distinctValues : Set.InjOn base (ramification : Set Plane)
  regular : ∀ a ∈ domain d, a ∉ ramification → PositiveAt base a
  simple : ∀ a ∈ ramification, SimpleAt base a
  sheets : ∀ z : ℂ, ‖z‖ ≤ 1 → z ∉ base '' (ramification : Set Plane) →
    Nonempty ({a : Plane // a ∈ domain d ∧ base a = z} ≃ Fin n)

/-- A fiber coordinate placing a given disk projection in the bidisk as an
embedded surface, with its boundary away from the corners of the bidisk. -/
def FiberEmbedding {d n : ℕ} (P : Projection d n) (q : Plane → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) q ∧ (∀ a ∈ domain d, ‖q a‖ < 1) ∧
  Set.InjOn (fun a => (P.base a, q a)) (domain d) ∧
  ∀ a ∈ domain d, Function.Injective (fderiv ℝ (fun x => (P.base x, q x)) a)

/-- On the rims this puts the base circle and open fiber disk into the
standard zero-framed solid torus in three-space. -/
noncomputable def torusMap (p q : Plane → ℂ) (a : Plane) : R3 :=
  BraidClosure.mkR3 ((2 + (q a).re) * (p a).re) ((2 + (q a).re) * (p a).im) (q a).im

end Submission.Lib.BraidedSurface
