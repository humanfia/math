import Mathlib

open Set InnerProductSpace

namespace Submission.Obl.Root
namespace WeakMongeAmpere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The image of a set under all supporting vectors of a finite potential. -/
def subgradientImage (φ : E → ℝ) (s : Set E) : Set E :=
  {y | ∃ x ∈ s, ∀ z, φ x + inner ℝ y (z - x) ≤ φ z}

/-- A lower convex function has a larger subgradient image over a bounded
comparison region whose boundary has the opposite ordering. -/
theorem subgradientImage_mono_of_boundary
    {u v : E → ℝ} (hu : ConvexOn ℝ univ u)
    {s : Set E} (hs : IsOpen s) (hb : Bornology.IsBounded s)
    (hinside : ∀ x ∈ s, u x < v x)
    (hboundary : ∀ x ∈ frontier s, v x ≤ u x) :
    subgradientImage v s ⊆ subgradientImage u s := by
  intro y hy
  obtain ⟨x, hx, hy⟩ := hy
  let f : E → ℝ := fun z => u z - inner ℝ y z
  have huc : Continuous u := continuousOn_univ.mp (hu.continuousOn isOpen_univ)
  have hfc : Continuous f := huc.sub (continuous_const.inner continuous_id)
  have hstrict : ∀ z ∈ closure s \ s, f x < f z := by
    intro z hz
    have hzb : z ∈ frontier s := by
      rw [frontier, hs.interior_eq]
      exact hz
    have h1 := hy z
    have h2 := hboundary z hzb
    have h3 := hinside x hx
    dsimp [f]
    rw [inner_sub_right] at h1
    linarith
  obtain ⟨z, hz, hmin⟩ := hb.isCompact_closure.exists_isLocalMin_mem_open
    subset_closure hfc.continuousOn (subset_closure hx) hstrict hs
  have hfconv : ConvexOn ℝ univ f := by
    exact hu.sub ((InnerProductSpace.toDual ℝ E y).toLinearMap.concaveOn convex_univ)
  refine ⟨z, hz, fun w => ?_⟩
  have h := IsMinOn.of_isLocalMin_of_convex_univ hmin hfconv w
  dsimp [f] at h
  rw [inner_sub_right]
  linarith

end WeakMongeAmpere
end Submission.Obl.Root
