import Mathlib

-- Adapted from: here:o017
-- The local frame hypotheses follow the interface of x0037’s smooth_frame_of_spin_lift.

/-! # Circle transition functions and square roots on refinements -/

namespace Submission.Lib.TangentCircle

open Set
open scoped Manifold ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- Smooth unit-complex changes of coordinates, indexed by a finite open cover. -/
structure CircleCocycle (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] where
  size : ℕ
  baseSet : Fin size → Set M
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  cover : ∀ x, ∃ i, x ∈ baseSet i
  change : Fin size → Fin size → M → ℂ
  smooth_change : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (change i j) (baseSet i ∩ baseSet j)
  norm_change : ∀ i j, ∀ x ∈ baseSet i ∩ baseSet j, ‖change i j x‖ = 1
  change_self : ∀ i, ∀ x ∈ baseSet i, change i i x = 1
  change_comp : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k,
    change j k x * change i j x = change i k x

/-- Fix the first coordinate and multiply the last two, regarded as a complex number, by z. -/
def axialRotation (z : ℂ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0, z.re * v 1 - z.im * v 2, z.im * v 1 + z.re * v 2]

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The changes act on local tangent frames as rotations of their last two axes. -/
def CircleCocycle.PresentsTangent [IsManifold I ∞ M] (c : CircleCocycle I M) : Prop :=
  ∃ B : Fin c.size → (x : M) → (Fin 3 → ℝ) →ₗ[ℝ] TangentSpace I x,
    (∀ i, ∀ x ∈ c.baseSet i, Function.Injective (B i x)) ∧
    (∀ i k, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, B i x (Pi.basisFun ℝ (Fin 3) k)⟩ : TangentBundle I M)) (c.baseSet i)) ∧
    ∀ i j, ∀ x ∈ c.baseSet i ∩ c.baseSet j, ∀ v,
      B j x (axialRotation (c.change i j x) v) = B i x v

variable {F K X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [TopologicalSpace X] [ChartedSpace K X]

/-- A square root of the pulled-back cocycle, expressed on a refinement of its cover. -/
def CircleCocycle.HasSquareRootOver (c : CircleCocycle I M) (J : ModelWithCorners ℝ F K)
    (f : X → M) : Prop :=
  ∃ (d : CircleCocycle J X) (r : Fin d.size → Fin c.size),
    (∀ i, MapsTo f (d.baseSet i) (c.baseSet (r i))) ∧
    ∀ i j, ∀ x ∈ d.baseSet i ∩ d.baseSet j, d.change i j x ^ 2 = c.change (r i) (r j) (f x)

/-- Test the cocycle on compact embedded smooth surfaces, including one-sided surfaces.
The subtype topology gives the embedding, and the derivative condition gives the immersion. -/
def CircleCocycle.HasSquareRootsOnSurfaces (c : CircleCocycle I M) : Prop :=
  ∀ (s : Set M) [ChartedSpace (Fin 2 → ℝ) s] [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ s]
    [CompactSpace s], ContMDiff 𝓘(ℝ, Fin 2 → ℝ) I ∞ (Subtype.val : s → M) →
    (∀ y : s, Function.Injective (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (Subtype.val : s → M) y)) →
    c.HasSquareRootOver 𝓘(ℝ, Fin 2 → ℝ) (Subtype.val : s → M)

end Submission.Lib.TangentCircle
