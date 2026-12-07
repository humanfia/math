import Mathlib
open Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- A smooth potential constant on the fibers of a surjective local diffeomorphism descends
smoothly. -/
theorem exists_smooth_potential_descend (π : N → M) (hπ : Function.Surjective π)
    (hlocal : IsLocalDiffeomorph J I ∞ π) (u : N → ℝ) (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u)
    (hfiber : ∀ p q, π p = π q → u p = u q) :
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ v ∧ ∀ p, v (π p) = u p := by
  classical
  choose s hs using hπ
  let v : M → ℝ := fun x => u (s x)
  have hv : ∀ p, v (π p) = u p := fun p => hfiber (s (π p)) p (hs (π p))
  refine ⟨v, ?_, hv⟩
  intro x
  have hl := hlocal (s x)
  have hg : ContMDiffAt I J ∞ hl.localInverse x := by
    simpa only [hs] using hl.contMDiffAt_localInverse
  have hp : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (u ∘ hl.localInverse) x :=
    (hu (hl.localInverse x)).comp x hg
  apply hp.congr_of_eventuallyEq
  have hev : (π ∘ hl.localInverse) =ᶠ[𝓝 x] id := by
    simpa only [hs] using hl.localInverse_eventuallyEq_right
  filter_upwards [hev] with y hy
  change v y = u (hl.localInverse y)
  exact (congrArg v hy.symm).trans (hv (hl.localInverse y))

end Submission.Obl.SphereFlow__surface_rounding.Complex
