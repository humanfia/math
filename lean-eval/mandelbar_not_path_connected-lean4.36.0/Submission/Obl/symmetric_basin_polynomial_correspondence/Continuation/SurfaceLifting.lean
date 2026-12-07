import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.LeanPool.JacobianDiffgeo.Surface.InverseFunction

open Set Filter Topology Function
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- A continuous lift through a locally biholomorphic map is holomorphic.
This separates the elementary analytic lifting step from uniformization. -/
theorem holomorphic_of_continuous_lift
    {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    {π : Y → Z} {f : X → Z} {L : X → Y}
    (hπ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω π)
    (hπn : ∀ y : Y, mfderiv 𝓘(ℂ) 𝓘(ℂ) π y ≠ 0)
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) (hL : Continuous L) (he : π ∘ L = f) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω L := by
  intro x
  obtain ⟨e, hxe, hπe, _, hei⟩ :=
    RS.exists_openPartialHomeomorph_of_mfderiv_ne_zero (hπ (L x)) (hπn (L x))
  have hfx : f x = e (L x) := by rw [← congrFun he x]; exact hπe hxe
  have hft : f x ∈ e.target := by rw [hfx]; exact e.map_source hxe
  have hd := (hei.contMDiffAt (e.open_target.mem_nhds hft)).comp x (hf x)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hL.continuousAt.tendsto.eventually (e.open_source.mem_nhds hxe)] with w hw
  change L w = e.symm (f w)
  rw [← congrFun he w]
  change L w = e.symm (π (L w))
  rw [hπe hw, e.left_inv hw]

/-- A holomorphic self-map lifts through an unramified holomorphic covering
whose source is simply connected, with a prescribed fixed lift. -/
theorem exists_holomorphic_fixed_lift
    {D S : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ω D]
    [SimplyConnectedSpace D] [LocallyPathConnectedSpace D]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {π : D → S} {h : S → S} {a : D}
    (hcov : IsCoveringMap π) (hπ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω π)
    (hπn : ∀ w : D, mfderiv 𝓘(ℂ) 𝓘(ℂ) π w ≠ 0)
    (hh : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω h) (hfix : h (π a) = π a) :
    ∃ H : D → D, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω H ∧ H a = a ∧
      ∀ w : D, π (H w) = h (π w) := by
  let f : C(D, S) := ⟨h ∘ π, hh.continuous.comp hcov.continuous⟩
  obtain ⟨H, ⟨hHa, hHπ⟩, _⟩ := hcov.existsUnique_continuousMap_lifts f a a hfix.symm
  refine ⟨H, holomorphic_of_continuous_lift hπ hπn (hh.comp hπ) H.continuous hHπ, hHa, ?_⟩
  intro w
  exact congrFun hHπ w

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
